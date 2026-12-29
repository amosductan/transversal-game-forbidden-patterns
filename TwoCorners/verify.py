"""Rebuild in a fresh temporary directory by default. Windows, Python 3.11+, Lean 4.36.0."""
from pathlib import Path
import argparse
import re
import sys
import subprocess
from tempfile import TemporaryDirectory
from job import install, CAP

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'Deletion'))
import verify as earlier

base = earlier.base
SOURCES = ('Balls','Play','Opening','Corners','Threats','Budget','Charge','Finish','Victory')
CHECKS = ('diagonal','blocked','play','unsafeBound','surviving','failed','both','single','finish','opening','weighted','unrestrictedO','gBound','gEstimate','ten','tenShared','tenFamilies')

def assemble():
    """Preserve the bodies, consolidating their imports for a single replay."""
    files = {'Guan': earlier.upstream(False)}
    imports=['import Guan']
    chunks=[]
    for name in SOURCES:
        folder=HERE.parent/'Deletion' if name in ('Balls','Play','Opening') else HERE
        payload=(folder/(name+'.lean')).read_bytes()
        print(name,base.digest(payload),flush=True)
        source=payload.decode('utf8')
        for cmd in re.findall(r'^import [^\r\n]+',source,flags=re.M):
            target=cmd.split()[1]
            if target not in SOURCES and cmd not in imports:
                imports.append(cmd)
        chunks.append('-- '+name+'.lean\n'+re.sub(r'^import .*$', '',source,flags=re.M))
    files['TwoCornerProof']='\n'.join(imports+chunks).encode('utf8')
    return files

def build(root, args):
    limit = install()
    pkgs = args.packages.resolve()
    env = earlier.environment(root, pkgs)
    env['LEAN_NUM_THREADS'] = '1'
    lean = args.bin.resolve() / 'lean.exe'
    def run(cmd):
        res = subprocess.run(cmd,cwd=root,env=env,encoding='utf8',errors='replace',
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if res.returncode:
            print(res.stdout)
            raise SystemExit(res.returncode)
        return res.stdout.strip()
    version = run([lean,'--version'])
    rev = run(['git','-C',pkgs/'mathlib','rev-parse','HEAD'])
    if 'version 4.36.0,' not in version or rev != base.MATHLIB:
        raise ValueError((version,rev))
    print(version, 'Mathlib',rev,'Guan',base.REV,'job cap',CAP,flush=True)
    files = assemble()
    reports=set()
    for name,data in files.items():
        (root/(name+'.lean')).write_bytes(data)
        print(name,base.digest(data),flush=True)
        output=run([lean,'-j1','-o',name+'.olean',name+'.lean'])
        reports.update(output.splitlines())
        warnings = output.count(': warning:')
        if name!='Guan' and output: print(output,flush=True)
        if "uses 'sorry'" in output or (warnings and name!='Guan'):
            raise ValueError('Unexpected warning in '+name)
        print(name,'compiled, warnings:',warnings,flush=True)
    for name in CHECKS:
        if f"'Corners.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in reports:
            raise ValueError('Unexpected or absent axiom list for '+name)
    print(len(CHECKS),'axiom reports verified',flush=True)
    if args.replay:
        for name in files:
            print(run([lean.with_name('leanchecker.exe'),'-v',name]),flush=True)
            print(name,'replay complete',flush=True)
    print('Peak job memory MiB',round(limit()/2**20,2),flush=True)
    if not 0 < limit() <= CAP:
        raise ValueError('Job accounting failed')

if __name__=='__main__':
    sys.stdout.reconfigure(encoding='utf8')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--packages',type=Path,default=Path.home()/'Downloads/Claude Code Sandbox/lean-math-lab/.lake/packages')
    p.add_argument('--bin',type=Path,default=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin')
    p.add_argument('--replay',action='store_true')
    a=p.parse_args()
    with TemporaryDirectory(prefix='corner-lean-') as root:
        build(Path(root),a)
