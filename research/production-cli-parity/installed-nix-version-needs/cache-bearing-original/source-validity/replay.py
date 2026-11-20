#!/usr/bin/env python3
"""Rebuild the five additive leaves over independently verified original imports."""
import argparse,gzip,hashlib,json,os,pathlib,subprocess
p=argparse.ArgumentParser(description=__doc__)
for n in ['sdk','cache-imports','f8-imports','out']:p.add_argument('--'+n,type=pathlib.Path,required=True)
p.add_argument('inputs',type=pathlib.Path,nargs='*');a=p.parse_args();here=pathlib.Path(__file__).resolve().parent
a.out.mkdir(parents=True,exist_ok=False)
index=json.loads(gzip.decompress((here/'closure.json.gz').read_bytes()));sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
roots=[a.cache_imports.resolve(),a.f8_imports.resolve()]
for n,i in index.items():
 if i['category']=='additive':continue
 f=next((r.joinpath(*n.split('.')).with_suffix('.olean')for r in roots if r.joinpath(*n.split('.')).with_suffix('.olean').is_file()),None)
 assert f and sha(f)==i['facets']['.olean'],n
sdk=a.sdk.resolve();env={**os.environ,'PATH':str(sdk/'bin')+os.pathsep+os.environ.get('PATH',''),'LEAN_PATH':os.pathsep.join(map(str,[a.out.resolve(),*roots]))}
for n in ['IndexBindings','ValidityTransfer','SourceRows','SourceResume','SourceDrop']:
 src=here/'source'/(n+'.lean');assert sha(src)==index[n]['sourceSha'],n
 subprocess.run([sdk/'bin/lean','-DwarningAsError=true','-o',a.out.resolve()/(n+'.olean'),src.name],cwd=src.parent,env=env,check=True)
subprocess.run([sdk/'bin/leanchecker','SourceDrop'],env=env,check=True)
if a.inputs:subprocess.run([sdk/'bin/lean','-DwarningAsError=true','--run',here/'source/SourceControls.lean',*[i.resolve()for i in a.inputs]],env=env,check=True)
