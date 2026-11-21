"""Build the affected Main reverse only (no native build); retain the resulting VM directory."""
import argparse,concurrent.futures,gzip,json,os,subprocess,shutil
from pathlib import Path
from audit import run
k=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
for n in ['repo','sdk','donor','target']:p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args();repo,sdk,donor,d=[x.resolve()for x in (a.repo,a.sdk,a.donor,a.target)]
d.mkdir(exist_ok=False);pin='6a3453d7281a7ed69f8bf580b7eefad799bf5c70'
def show(file):return subprocess.check_output(['git','-C',repo,'show',pin+':'+file])
v=d.parent/'version'
if v.exists():assert v.read_bytes()==show('version')
else:v.write_bytes(show('version'))
previous=k.parent/'selected-bindings.json.gz';base=json.load(gzip.open(previous));goal=json.load(gzip.open(k/'bindings.json.gz'));pending={n for n in goal if goal[n]['source']!=base[n]['source']}
while nextLayer:={n for n,r in goal.items() if set(r['direct'])&pending}-pending:pending.update(nextLayer)
assert len(pending)==89
for n,r in base.items():
 f=Path(n.replace('.','/')+'.lean');dst=d/f;dst.parent.mkdir(parents=True,exist_ok=True)
 if n.startswith('Patchelf.'):dst.write_bytes(show('lean/'+str(f)))
 else:shutil.copyfile(donor/f,dst)
 if n not in pending:
  for ext in ['.olean',*r['facets']]:shutil.copyfile(donor/f.with_suffix(ext),dst.with_suffix(ext))
done=set(base)-pending
def build(n):
 f=Path(n.replace('.','/')+'.lean');subprocess.run([sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],cwd=d,env={**os.environ,'LEAN_PATH':str(d)},check=True);return n
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as exe:
 while pending:
  ready=[n for n in pending if set(goal[n]['direct'])<=done];assert ready
  for n in exe.map(build,ready):done.add(n);pending.remove(n)
assert run(repo,previous,d,sdk,pin)==goal
print('Rebuilt 89; copied 55 by value; all 144 source, direct imports and VM facets verified')
