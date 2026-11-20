"""Compile the bounded original-state class proof atop its verified combined fitting donor."""
from pathlib import Path
import argparse,hashlib,gzip,json,os,subprocess as sp
p=argparse.ArgumentParser()
for k in ['donor','joint','sdk','fixtures','work']:p.add_argument('--'+k,required=True,type=Path)
p.add_argument('--extra-old',type=Path)
p.add_argument('--compare',action='store_true')
a=p.parse_args();here=Path(__file__).resolve().parent;w=a.donor.resolve();b=a.joint.resolve();s=a.sdk.resolve();d=a.work.resolve();d.mkdir(parents=True,exist_ok=True)
lib=d/'lib';lib.mkdir(exist_ok=True);roots=[lib,b/'joint',b/'old']+([a.extra_old.resolve()] if a.extra_old else [])+[w/'lib']
env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,roots)),'PATH':str(s/'bin')+':'+os.environ['PATH']}
data=json.loads(gzip.decompress((here/'results/census.json.gz').read_bytes()))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rel=lambda n,ext:Path(*n.split('.')).with_suffix(ext)
targets=['ActualClass','DerivedCase']+(['PlainOrdinary','ClassCase'] if a.compare else [])
seen=set()
def build(n):
 if n in seen:return
 v=data[n];f=rel(n,'.lean');o=rel(n,'.olean')
 for name in v['direct']:build(name)
 src=next((f0 for f0 in [here/'source'/f,here/'comparison'/f,here/'phase'/f,b/'source'/f,w/'src'/f] if f0.exists() and sha(f0)==v['source']),None)
 assert src,n
 fresh=src.is_relative_to(here)
 if fresh:
  (d/f).write_bytes(src.read_bytes())
  deps=sp.check_output(['lean','--deps',f],env=env,cwd=d,text=True).splitlines()
  edges={}
  for dep in map(Path,deps):
   if dep.is_relative_to(s):continue
   rt=next(x for x in roots if dep.is_relative_to(x))
   edges['.'.join(dep.relative_to(rt).with_suffix('').parts)]=sha(dep)
  assert edges==v['direct'],n
  sp.run(['lean','-j1','-DwarningAsError=true','-o',lib/o,f],env=env,cwd=d,check=True)
 obj=next(x/o for x in roots if (x/o).is_file())
 assert sha(obj)==v['olean'],n
 seen.add(n)
for n in targets:build(n)
sp.run(['leanchecker','ActualClass'],env=env,cwd=lib,check=True)
fixture=a.fixtures.resolve()/'cached-consumer.so'
final=d/'ordinary.elf'
sp.run(['lean','--run',d/'DerivedCase.lean',fixture,final],env=env,cwd=d,check=True)
assert sha(final)=='65b7fbd5d5db5e71e64c3b7b6df52b57caede69a654b20b5f63d6430737fb628'
sp.run(['lean','--run',here/'source/NulCases.lean',fixture],env=env,cwd=d,check=True)
print('verified',len(seen),'source/facet records')
