"""Check the deletion theorem in fresh temporary Lean modules with pinned inputs."""
from pathlib import Path
import argparse
import os
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'Connection'))
import verify_connection as base


def upstream(fetch=False):
    chunks = [base.IMPORTS]
    for name in base.MODULES:
        body = re.sub(r'^import .*$', '', base.source(name, fetch), flags=re.M)
        chunks.append(f'-- Guan, project/{name}.lean\n' + body)
    # Reuse the verified proof again with a stronger conclusion. Expose the
    # corner, permutation and missing row already constructed before phase 2.
    body = base.source('TheoremA', fetch)
    proof = body.split('theorem phase1_base ', 1)[1].split('/-- **Lemma 5**', 1)[0]
    old = '(hinv : Phase1Inv k p) : XCanWin 4 p := by'
    new = '''(hinv : Phase1Inv k p) :
    ∃ (σ : Equiv.Perm (Fin n)) (b : Fin n) (c : Cell n),
      c ∉ p.occupied ∧ (p.playX c).X = nearMatching σ b ∧
      (∃ d, d ∉ (p.playX c).occupied) ∧
      ∀ d, d ∉ (p.playX c).occupied →
        ¬ HasTransversal ((p.playX c).playO d).O ∧
          XCanWin 3 ((p.playX c).playO d) := by'''
    step = 'refine Or.inr ⟨(e, f), ?_, Or.inr ?_⟩'
    if proof.count(old) != 1 or proof.count(step) != 1:
        raise ValueError('Guan proof context mismatch')
    proof = proof.replace(old, new).replace(step,'refine ⟨σ, b, (e, f), ?_, hMeq, ?_⟩')
    chunks += ['namespace Transversal\nopen Finset\nopen scoped Classical\nvariable {n : ℕ}',
               'theorem cornerWitness ' + proof, 'end Transversal']
    return '\n'.join(chunks).encode('utf8')


def environment(work, packages):
    dirs = [str(d/'.lake/build/lib/lean') for d in sorted(packages.iterdir()) if d.is_dir()]
    return dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *dirs]))


NAMES = ('Guan', 'Balls', 'Play', 'Opening', 'Result', 'Cluster')
REPORTS = ('Transversal.cornerWitness', 'Deletion.excluded_le', 'Deletion.unrestricted',
           'Deletion.chooseColumn', 'Deletion.unionBound', 'Deletion.arbitraryDeletions',
           'Deletion.shared', 'Deletion.ten', 'Deletion.clustered', 'Deletion.tenCluster')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packages', type=Path, help='Existing Mathlib Lake .lake/packages folder')
    parser.add_argument('--bin', type=Path, default=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin')
    parser.add_argument('--replay', action='store_true', help='Replay all six modules')
    parser.add_argument('--verbose', action='store_true', help='Print all compiler diagnostics')
    parser.add_argument('--fetch', action='store_true', help='Fetch any missing public Guan sources')
    args = parser.parse_args()
    packages = args.packages.resolve()
    ext = '.exe' if os.name == 'nt' else ''
    lean = args.bin.resolve() / ('lean'+ext)
    version = base.run([lean, '--version'], HERE, os.environ).strip()
    print(version)
    if 'version 4.36.0,' not in version:
        raise ValueError('Lean version mismatch')
    rev = base.run(['git','-C', packages/'mathlib','rev-parse','HEAD'], HERE, os.environ).strip()
    if rev != base.MATHLIB:
        raise ValueError('Wrong Mathlib revision')
    print('Mathlib', rev)
    files = {'Guan': upstream(args.fetch)}
    print('Guan', base.REV, 'verified', len(base.MODULES), 'source hashes')
    for name in NAMES[1:]:
        files[name] = (HERE / (name+'.lean')).read_bytes()
    with TemporaryDirectory(prefix='transversal-families-') as tmp:
        root = Path(tmp)
        env = environment(root, packages)
        reports = set()
        for name, data in files.items():
            print(name, base.digest(data), flush=True)
            (root / (name+'.lean')).write_bytes(data)
            output = base.run([lean, '-o', name+'.olean', name+'.lean'], root, env)
            reports.update(output.splitlines())
            warnings = [s for s in output.splitlines() if ': warning:' in s]
            if args.verbose or (warnings and name != 'Guan'):
                print(output)
            if "uses 'sorry'" in output or (warnings and name != 'Guan'):
                raise ValueError('Unexpected compiler warning in '+name)
            print(name, 'compiled, warnings:',len(warnings))
        for name in REPORTS:
            report = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if report not in reports:
                raise ValueError('Unexpected or absent axiom list for '+name)
            print(report, flush=True)
        if args.replay:
            for name in NAMES:
                print(base.run([lean.with_name('leanchecker'+ext), '-v', name], root, env).strip(),flush=True)
                print(name, 'replay complete',flush=True)


if __name__ == '__main__':
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf8')
    main()
