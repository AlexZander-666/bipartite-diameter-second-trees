"""Recompile all project modules and replay their environments with the Lean kernel."""
import os, re, json, hashlib, subprocess as sp
from pathlib import Path
from sys import argv
os.chdir(Path(__file__).resolve().parent)
env=dict(os.environ, LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1", GIT_OPTIONAL_LOCKS="0")
def capture(*args):
    return sp.check_output(args,env=env,text=True).strip()
def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def check(test, name):
    if not test: raise RuntimeError(name)
def axioms(txt):
    return re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",txt,re.M)
def validate(txt,targets):
    entries=axioms(txt)
    check(len(entries)==len(targets) and {n for n,_ in entries}==set(targets),'incomplete audit')
    for n,a in entries:
        check({v.strip() for v in a.split(',') if v.strip()} <= {'propext','Classical.choice','Quot.sound'},n)
mods=Path("modules.txt").read_text().split()+['Audit']
check(set(p.stem for p in Path('.').glob('*.lean'))==set(mods),'module inventory')
files=[m+'.lean' for m in mods]+['lake-manifest.json','lean-toolchain','lakefile.toml','modules.txt','check.py']
initial={f:digest(f) for f in files}
out=Path('.lake/build/lib/lean')
check(not out.exists(),'use a fresh checkout')
out.mkdir(parents=True)
prefix=Path(capture('lean','--print-prefix'))
version=capture(str(prefix/'bin/lean'),'--version')
check('version '+Path('lean-toolchain').read_text().strip().split(':v')[1]+',' in version,'toolchain')
print(version,flush=True)
paths=[str(out.resolve())]
for p in json.load(open('lake-manifest.json'))['packages']:
    d=Path('.lake/packages')/p['name']
    head=capture('git','-C',str(d),'rev-parse','HEAD')
    check(head==p['rev'] and not capture('git','-C',str(d),'status','--porcelain','--untracked-files=no'),p['name'])
    print(p['name'],head,flush=True)
    paths.append(str((d/'.lake/build/lib/lean').resolve()))
env['LEAN_PATH']=os.pathsep.join(paths)
for n in ['LEAN_SRC_PATH','LEAN_SYSROOT']:env.pop(n,None)
for m in mods:
    print('Compiling',m,initial[m+'.lean'],flush=True)
    r=sp.run([str(prefix/'bin/lean'),'-j1','-DwarningAsError=true','-o',str(out/(m+'.olean')),m+'.lean'],env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    print(r.stdout,end='',flush=True)
    r.check_returncode()
    if m=='Audit':
        targets=re.findall(r'^#print axioms (\S+)$',Path('Audit.lean').read_text(),re.M)
        validate(r.stdout,targets)
        check('P285.strictSecond' in targets,'main theorem')
        print('Axioms checked',len(targets),flush=True)
with Path(argv[1]).open('x') as log:
    for m in mods:
        print('Checking',m,flush=True)
        r=sp.run([str(prefix/'bin/leanchecker'),'--verbose',m],env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        log.write(r.stdout);log.flush()
        r.check_returncode()
        check(r.stdout.strip()=='replaying '+m,'kernel module mismatch: '+m)
check(initial=={f:digest(f) for f in files},'source drift')
print('PASS',len(mods),'modules built and replayed',flush=True)
