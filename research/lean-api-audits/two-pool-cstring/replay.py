#!/usr/bin/env python3
import argparse,hashlib,json,os,pathlib,shutil,subprocess
p=argparse.ArgumentParser()
p.add_argument('--sdk',type=pathlib.Path,required=True)
p.add_argument('--imports',type=pathlib.Path,required=True,help='coherent compiled common-pool production root')
p.add_argument('--production',type=pathlib.Path,required=True,help='matching lean source directory')
p.add_argument('--out',type=pathlib.Path,required=True)
a=p.parse_args()
a.sdk=a.sdk.resolve();a.imports=a.imports.resolve();a.production=a.production.resolve();a.out=a.out.resolve()
a.out.mkdir(parents=True,exist_ok=False)
here=pathlib.Path(__file__).resolve().parent
receipt=json.loads((here/'receipt.json').read_text())
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
for name,digest in receipt['lower_sources'].items():
    assert sha(a.production/name)==digest,name
for f in here.glob('*.lean'):shutil.copy(f,a.out/f.name)
env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join(map(str,[a.out,a.imports]))
results=[]
for name in receipt['fresh_proof_leaves']:
    r=subprocess.run([str(a.sdk/'bin/lean'),'-DwarningAsError=true','-DmaxHeartbeats=200000','-o',name+'.olean',name+'.lean'],cwd=a.out,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (a.out/(name+'.log')).write_text(r.stdout)
    assert r.returncode==0,r.stdout
    assert 'sorryAx' not in r.stdout
    results.append({'module':name,'source_sha256':sha(a.out/(name+'.lean')),'olean_sha256':sha(a.out/(name+'.olean'))})
assert 'PASS seven actual reader/prefix controls' in (a.out/'Controls.log').read_text()
(a.out/'result.json').write_text(json.dumps({'status':'PASS','fresh':results,'scope':'four additive proof/control modules on supplied coherent production; no product build or Mathlib import'},indent=2)+'\n')
print('PASS: actual append/min lookup, names/ref readers, seven controls')
