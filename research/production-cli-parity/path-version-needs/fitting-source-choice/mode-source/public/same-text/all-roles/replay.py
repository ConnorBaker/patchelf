"""Rebuild the public stored-fallback theorem on the verified same-text bridge and f8 libraries."""
import argparse, concurrent.futures, gzip, hashlib, json, os, re, shutil, subprocess
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
for name in ('base','parent','cli','lean','work'):p.add_argument('--'+name,type=Path,required=True)
p.add_argument('fixtures',nargs='*',type=Path)
a=p.parse_args()
here=Path(__file__).resolve().parent
repo=Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
w=a.work.resolve()
w.mkdir(exist_ok=False)
src=w/'source';src.mkdir()
out=w/'lib';out.mkdir()
index=json.load(gzip.open(here/'source-index.json.gz','rt'))
for mod,(rev,file) in json.loads((here/'dependencies.json').read_text()).items():
    (src/(mod+'.lean')).write_bytes(subprocess.check_output(['git','-C',repo,'show',rev+':'+file]))
for f in (here/'source').glob('*.lean'):shutil.copyfile(f,src/f.name)
libs=[out,a.base.resolve()/'lib',a.parent.resolve()/'lib',a.cli.resolve()]
todo={f.stem for f in src.glob('*.lean')}
for mod,rec in index.items():
    if mod in todo:
        assert hashlib.sha256((src/(mod+'.lean')).read_bytes()).hexdigest()==rec['sourceSha'],mod
    else:
        artifact=next((root/Path(*mod.split('.'))).with_suffix('.olean') for root in libs[1:] if (root/Path(*mod.split('.'))).with_suffix('.olean').is_file())
        assert hashlib.sha256(artifact.read_bytes()).hexdigest()==rec['facets']['.olean'],mod
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)),PATH=str(a.lean.resolve().parent)+os.pathsep+os.environ['PATH'])
deps={n:set(re.findall(r'^(?:public )?import ([\w.]+)',(src/(n+'.lean')).read_text(),re.M)) & todo for n in todo}
def check(m):
    f=out/(m+'.olean');r=subprocess.run([a.lean.resolve(),'-j1','-DwarningAsError=true','-o',f,m+'.lean'],cwd=src,env=env,text=True,capture_output=True)
    (w/(m+'.log')).write_text(r.stdout+r.stderr)
    r.check_returncode()
    if m in index:
        assert hashlib.sha256(f.read_bytes()).hexdigest()==index[m]["facets"][".olean"],m
done=set()
while done!=todo:
    wave=sorted(n for n in todo-done if deps[n]<=done)
    assert wave
    with concurrent.futures.ThreadPoolExecutor(3) as workers:list(workers.map(check,wave))
    done.update(wave)
subprocess.run([a.lean.resolve().with_name('leanchecker'),'OrdinaryModes'],cwd=src,env=env,check=True)
print('verified original imports and rebuilt',len(done),'sources including OrdinaryModes',flush=True)
if a.fixtures:
    dest=w/'outputs';dest.mkdir()
    subprocess.run([a.lean.resolve(),'--run',src/'AllModes.lean',dest,*(f.resolve() for f in a.fixtures)],cwd=src,env=env,check=True)
