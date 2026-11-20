"""Compile the research leaves over built 878d, then generate and reopen the twelve outputs."""
import argparse
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for key in ('lean','project','inputs','out'):
    parser.add_argument('--'+key, type=Path, required=True)
args = parser.parse_args()
lean, project, inputs, out = [getattr(args,key).resolve() for key in ('lean','project','inputs','out')]
parent = '878d0002503631c33106cf6df293d9228bc49815'
def git(*args, cwd=HERE):
    return subprocess.check_output(['git',*args],cwd=cwd).strip()
assert git('rev-parse','HEAD',cwd=project).decode()==parent
assert not git('diff','HEAD','--','.',cwd=project)
out.mkdir()
obj = out/'lib'
obj.mkdir()
project_obj = project/'.lake/build/lib/lean'
# Lean resolves a top-level module namespace in one search root.
for artifact in (project_obj/'Patchelf').rglob('*'):
    if artifact.is_file():
        link = obj/artifact.relative_to(project_obj)
        link.parent.mkdir(exist_ok=True,parents=True)
        link.symlink_to(artifact)
env = dict(os.environ,PATH=str(lean.parent)+os.pathsep+os.environ['PATH'],ELF_LEAN=str(lean),LEAN_PATH=os.pathsep.join(map(str,[
    obj,project_obj,project/'.lake/packages/Cli/.lake/build/lib/lean'])))
sources = {}
deps = {}
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def cmd(argv, **kwargs):
    return subprocess.run(argv,cwd=out,env=env,check=True,text=True,**kwargs)
def compile_module(name, source):
    output = obj/(name+'.olean')
    output.parent.mkdir(parents=True,exist_ok=True)
    cmd([lean,'-DwarningAsError=true','-DmaxHeartbeats=200000','-o',output,source])
    sources[name] = source
def closure(name):
    if name in deps: return
    source = sources.get(name,project/(name+'.lean'))
    direct = cmd([lean,'--deps',source],capture_output=True).stdout.splitlines()
    deps[name] = dict(source=sha(source),physical=len(source.read_text().splitlines()),
                      artifact=sha((obj if name in sources else project_obj)/(name+'.olean')),imports=[])
    for imported in map(Path,direct):
        base = next((b for b in [obj,project_obj] if imported.is_relative_to(b)),None)
        if base:
            key = str(imported.relative_to(base).with_suffix(''))
            deps[name]['imports'].append(key)
            closure(key)
for name,blob in [('ClassViewFrame','571966870bee43d0ba2cfa8af22021ec1251a32e'),
                  ('ClassDynamicReadback','e30db2e36c359fa88a970e1781597c987012d7fe')]:
    key='Patchelf/Elf/'+name
    source = out/(key+'.lean')
    source.parent.mkdir(parents=True,exist_ok=True)
    source.write_bytes(subprocess.check_output(['git','cat-file','blob',blob],cwd=HERE))
    compile_module(key,source)
for name in ['CopyBacking','BackingChoice','BackingLaw','ShiftedRows','PlacedRows','BackingMain']:
    dest = out/(name+'.lean')
    dest.write_bytes((HERE/(name+'.lean')).read_bytes())
    compile_module(name,dest)
for name in ('PlacedRows','BackingMain'):
    closure(name)
(out/'closure.json').write_text(json.dumps(deps,sort_keys=True,indent=2)+'\n')
cmd([lean.with_name('leanchecker'),'PlacedRows'])
def run(file,*args,**kw):
    return cmd([lean,'--run',file,*map(str,args)],**kw)
expected = json.loads((HERE/'receipts/summary.json').read_text())
pairs = []
for key,data in expected.items():
    page,name = key.split('/')
    src,dest = inputs/(name+'.guarded.so'),out/'targets'/page/(name+'.so')
    dest.parent.mkdir(parents=True,exist_ok=True)
    assert sha(src)==data['srcHash']
    run(HERE/'BackingMain.lean',page,src,dest)
    assert (sha(src),sha(dest))==(data['srcHash'],data['outHash'])
    pairs.extend([src,dest])
run(HERE/'observer/CheckShifted.lean',inputs,out/'targets')
run(HERE/'observer/Reopened.lean',*pairs)
cmd([sys.executable,HERE/'observer/compare.py',inputs,out/'targets',out/'semantics'])
assert json.loads((out/'semantics/summary.json').read_text())==expected
bad=(('8192',pairs[0],'unregistered mapping granule'),('4096',pairs[1],'no dynamic path'))
for page,file,error in bad:
    sentinel=out/'sentinel'
    sentinel.write_bytes(b'original')
    result=subprocess.run([lean,'--run', HERE/'BackingMain.lean',page,file,sentinel],cwd=out,env=env,capture_output=True)
    assert result.returncode!=0 and error.encode() in result.stderr and sentinel.read_bytes()==b'original'
