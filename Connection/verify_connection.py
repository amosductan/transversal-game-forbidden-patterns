"""Combine pinned public and private Lean sources, check both directions and optionally replay."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
REV = 'ac539582f5a07056076ae4138ed5c093c5b5cd07'
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
LOWER = '0c1b4d07db6766a41411b2ba306eed0d23568b9632b007a3de2d6c7b7732909e'
MODULES = dict(line.split() for line in """Basic 4bf14249fd8de36950ad481d35c786222a0b033a6035e0bec8b3043b722bb0fa
Game 0eaa1c23494f546b91637dc4ac2536b2e87fbeadf3169a5b2d049313efca67b6
Threat 2d58773982498850f7790566afd0de5f67818b0f3e80134a721418fde080efba
Rectangle ef43a0002280ade696fe70262c9510f27e79b19a299cd734f784b070df5a2e23
Convert cdfb7ca9dbfaca4f6c9b9efb1a80cf4a1495836364a0ba1d03f69f2a0cc63a5c
Phase1 7c274f7e9027b7fea41f3629110f53dc8ef7b8ed631f52545b6ba20829f2610d
Pairs 9c80594ae175f8a0c008e231fa958491e7d6fdef91d1a2a1b389c5cdca43c050
NoDeviation a606694b3dd8b109e5fa0dea7205a2fe67276f0ffb06692aee08c822c2cc8349
Phase2 4e11d2e5b65419fec0893e08a40f7f70e33277ca083826d469a06de5c41e90a4
TheoremA 4efdd8c26d82d5c78404fbea2f6c083210f04831bee74ab14ac37a1f6c575f0d""".splitlines())
IMPORTS = """import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Card
set_option maxHeartbeats 1200000
"""
THEOREMS = ('Transversal.theoremA_ge_four', 'Defense.noFastWin', 'Defense.minimumDeadline',
            'ExactDeadline.compare', 'ExactDeadline.exact', 'ExactDeadline.byPly')


def digest(data):
    return sha256(data).hexdigest()


def verify(data, expected, name):
    if digest(data) != expected:
        raise ValueError(f'Source hash mismatch: {name}')
    return data.decode('utf-8')


def source(name, fetch):
    path = HERE / 'upstream' / 'project' / (name + '.lean')
    if not path.exists() and fetch:
        url = f'https://raw.githubusercontent.com/keverage-guan/transversal/{REV}/lean_verification/project/{name}.lean'
        with urlopen(url, timeout=40) as stream:
            data = stream.read()
        verify(data, MODULES[name], name)
        path.parent.mkdir(exist_ok=True, parents=True)
        with path.open('xb') as f:
            f.write(data)
    if not path.exists():
        raise FileNotFoundError(f'{path} unavailable. Use --fetch for the public sources.')
    return verify(path.read_bytes(), MODULES[name], name)


def assemble(fetch):
    # Only import lines are removed from Guan's ten files. The local
    # namespace is changed at its two boundaries to avoid a Cell collision.
    chunks = [IMPORTS]
    for name in MODULES:
        body = re.sub(r'^import .*$', '', source(name, fetch), flags=re.M)
        chunks.append(f'-- Guan, project/{name}.lean\n' + body)
    lower = verify((HERE.parent / 'Defense' / 'Defense.lean').read_bytes(), LOWER, 'Defense')
    lower = re.sub(r'^import .*$', '', lower, flags=re.M)
    lower = lower.replace('namespace Transversal', 'namespace Defense').replace('end Transversal', 'end Defense')
    chunks += [lower, (HERE / 'Exact.lean').read_text(encoding='utf-8')]
    return '\n'.join(chunks).encode('utf-8')


def run(args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding='utf-8', errors='replace')
    if result.returncode:
        print(result.stdout)
        result.check_returncode()
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packages', type=Path, help='Existing Lean 4.36 Lake .lake/packages folder')
    parser.add_argument('--bin', type=Path, default=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin')
    parser.add_argument('--replay', action='store_true', help='Also run leanchecker on the combined module')
    parser.add_argument('--fetch', action='store_true', help='Download missing public .lean files only')
    parser.add_argument('--verbose', action='store_true', help='Show Lean diagnostics in full')
    opts = parser.parse_args()
    packages = opts.packages.resolve()
    ext = '.exe' if os.name == 'nt' else ''
    lean = opts.bin.resolve() / ('lean' + ext)
    version = run([lean, '--version'], HERE, os.environ).strip()
    print(version)
    if 'version 4.36.0,' not in version:
        raise ValueError('Lean version mismatch')
    rev = run(['git', '-C', packages/'mathlib', 'rev-parse', 'HEAD'], HERE, os.environ).strip()
    if rev != MATHLIB:
        raise ValueError('Mathlib version mismatch')
    print('Mathlib', rev)
    source_bytes = assemble(opts.fetch)
    print('Guan', REV, 'verified', len(MODULES), 'sources')
    print('Combined SHA-256', digest(source_bytes), flush=True)
    with TemporaryDirectory(prefix='transversal-deadline-') as tmp:
        (Path(tmp) / 'Deadline.lean').write_bytes(source_bytes)
        dirs = [str(d/'.lake/build/lib/lean') for d in sorted(packages.iterdir()) if d.is_dir()]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *dirs]))
        output = run([lean, '-o', 'Deadline.olean', 'Deadline.lean'], tmp, env)
        if opts.verbose:
            print(output)
        warnings = [l for l in output.splitlines() if ': warning:' in l]
        print(len(warnings), 'compiler warnings, use --verbose to inspect')
        for name in THEOREMS:
            line = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if line not in output.splitlines():
                raise ValueError(f'Unexpected or missing axiom report for {name}')
            print(line, flush=True)
        print('Combined proof and boundary examples passed', flush=True)
        if opts.replay:
            print(run([lean.with_name('leanchecker' + ext), '-v', 'Deadline'], tmp, env).strip())
            print('Module replay passed')


if __name__ == '__main__':
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8')
    main()
