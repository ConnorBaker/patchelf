#!/usr/bin/env python3
import argparse, pathlib, subprocess, os, json
p=argparse.ArgumentParser();p.add_argument('--sdk',required=True);p.add_argument('--parent',required=True);p.add_argument('--work',required=True);p.add_argument('--input',action='append',required=True);a=p.parse_args()
here=pathlib.Path(__file__).resolve().parent;src=here/'source' if (here/'source').exists() else here
work=pathlib.Path(a.work).resolve();work.mkdir(parents=True,exist_ok=True)
env=os.environ.copy();env['LEAN_PATH']=str(work)+':'+a.parent
lean=str(pathlib.Path(a.sdk)/'bin/lean');order=['ObjectSupport','PlannedField','ObjectInterpreter','ProjectedObjects','NominalAcquire','ObjectPairs','ObjectValues','RuntimeObjects','PairTraversal','ObjectWorlds','ObjectMeaning','ObjectCertify','ObjectCases']
for m in order:
 with (work/(m+'.log')).open('w') as out:subprocess.run([lean,'-j1','-DwarningAsError=true','-o',str(work/(m+'.olean')),m+'.lean'],cwd=src,env=env,stdout=out,stderr=subprocess.STDOUT,check=True)
runs=[]
for mode,inputs in [('normal',a.input),('note',a.input[:1]),('versym',a.input[:1]),('rela',a.input[:1])]:
 r=subprocess.run([lean,'-j1','-DwarningAsError=true','--run','ObjectCases.lean',mode,*map(lambda x:str(pathlib.Path(x).resolve()),inputs)],cwd=src,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True)
 (work/(mode+'.stdout')).write_text(r.stdout);expected='Except.error "changed projected declared object identity or bytes"' if mode=='note' else 'Except.ok'
 assert r.stdout.count(expected)==len(inputs),(mode,r.stdout);runs.append({'mode':mode,'inputs':inputs,'status':'pass'})
r=subprocess.run([str(pathlib.Path(a.sdk)/'bin/leanchecker'),'ObjectCertify'],cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);(work/'kernel.log').write_bytes(r.stdout);assert r.returncode==0
(work/'result.json').write_text(json.dumps({'scope':'source-only research reverse, not cold production/native','runs':runs,'kernel_exit':r.returncode},indent=2)+'\n')
print(work/'result.json')
