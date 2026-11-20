#!/usr/bin/env python3
"""Re-extract compiled declarations and verify frozen source/binding identity."""
import argparse, hashlib, json, os, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for n in ('lean','repo','parent','candidate','out'):p.add_argument('--'+n,type=Path,required=True)
p.add_argument('--old',default='7f00615');p.add_argument('--new',default='998693a')
p.add_argument('--exports',type=Path,default=Path(__file__).with_name('Exports.lean'))
a=p.parse_args()
for n in ('lean','repo','parent','candidate','out'):setattr(a,n,getattr(a,n).resolve())
a.out.mkdir(exist_ok=False)
sha=lambda b:hashlib.sha256(b).hexdigest()
source=a.exports.resolve().read_bytes()
exports=[]
for name,project in [('parent',a.parent),('candidate',a.candidate)]:
 d=a.out/name;d.mkdir();(d/'Exports.lean').write_bytes(source)
 env=dict(os.environ);env['LEAN_PATH']=os.pathsep.join(map(str,[project/'.lake/build/lib/lean',project/'.lake/packages/Cli/.lake/build/lib/lean']))
 with (d/'compile.log').open('w') as h:subprocess.run([str(a.lean),'-DwarningAsError=true','-DmaxHeartbeats=200000','Exports.lean'],cwd=d,env=env,stdout=h,stderr=subprocess.STDOUT,check=True)
 exports.append({r['name']:r for r in json.loads((d/'exports.json').read_text())})
old,new=exports
retained={n:r for n,r in old.items() if not r['private']}
for n,r in retained.items():
 assert n in new,n
 assert (r['type'],r['levels'])==(new[n]['type'],new[n]['levels']),n
 if r['kind']=='definition':assert r['value']==new[n]['value'],n
for r in new.values():assert set(r['axioms'])<={'propext','Classical.choice','Quot.sound'},r['name']
files=subprocess.check_output(['git','-C',str(a.repo),'ls-tree','-r','--name-only',a.old,'lean'],text=True).splitlines()
inputs=0
for f in files:
 if not (f.endswith(('.lean','.c')) or f in ('lean/lean-toolchain','lean/lake-manifest.json')):continue
 for commit,project in [(a.old,a.parent),(a.new,a.candidate)]:
  b=subprocess.check_output(['git','-C',str(a.repo),'show',commit+':'+f]);assert (project/f[5:]).read_bytes()==b,f
 inputs+=1
bindings=[]
for sf in (a.candidate/'.lake/build/ir').rglob('*.setup.json'):
 r=json.loads(sf.read_text())
 for dep,arts in r['importArts'].items():
  selected=a.candidate/Path(*dep.split('.')).with_suffix('.lean')
  if not selected.exists():continue
  artifact=next(Path(x) for x in arts if x.endswith('.olean'));assert artifact.exists()
  prefix,relative=str(artifact).split('/.lake/build/lib/lean/',1)
  compiled=Path(prefix)/Path(relative).with_suffix('.lean')
  assert compiled.read_bytes()==selected.read_bytes(),(r['name'],dep)
  bindings.append({'module':r['name'],'dependency':dep,'sha256':sha(selected.read_bytes())})
x=a.parent/'.lake/build/bin/patchelf';y=a.candidate/'.lake/build/bin/patchelf';assert x.read_bytes()==y.read_bytes()
result={'source_inputs':inputs,'bindings':len(bindings),'mismatches':0,'public_types_exact':len(retained),'public_definition_bodies_exact':sum(r['kind']=='definition' for r in retained.values()),'owned_standard_axioms':len(new),'executable_sha256':sha(y.read_bytes())}
(a.out/'bindings.json').write_text(json.dumps(bindings,indent=2));(a.out/'result.json').write_text(json.dumps(result,indent=2));print(json.dumps(result))
