#!/usr/bin/env python3
import argparse,pathlib,subprocess,os,json,hashlib
p=argparse.ArgumentParser();p.add_argument('--sdk',required=True);p.add_argument('--parent',required=True);p.add_argument('--work',required=True);p.add_argument('--input',action='append',required=True);a=p.parse_args()
here=pathlib.Path(__file__).resolve().parent;src=here/'source' if (here/'source').exists() else here
work=pathlib.Path(a.work).resolve();work.mkdir(parents=True,exist_ok=True)
env=os.environ.copy();env['LEAN_PATH']=str(work)+':'+a.parent
lean=str(pathlib.Path(a.sdk)/'bin/lean');order=['SectionCopy','BackedObject','BackedPairs','BackedRuntime','BackedRetention','BackedCases']
for m in order:
 with (work/(m+'.log')).open('w') as out:subprocess.run([lean,'-j1','-DwarningAsError=true','-o',str(work/(m+'.olean')),m+'.lean'],cwd=src,env=env,stdout=out,stderr=subprocess.STDOUT,check=True)
runs=[]
for mode,inputs in [('normal',a.input),('note',a.input[:1]),('versym',a.input[:1]),('rela',a.input[:1])]:
 r=subprocess.run([lean,'-j1','--run','BackedCases.lean',mode,*[str(pathlib.Path(x).resolve()) for x in inputs]],cwd=src,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True)
 (work/(mode+'.stdout')).write_text(r.stdout);expected='Except.error "changed retained section content"' if mode=='note' else 'Except.ok'
 assert r.stdout.count(expected)==len(inputs),(mode,r.stdout)
 runs.append({'mode':mode,'input_sha256':[hashlib.sha256(pathlib.Path(x).read_bytes()).hexdigest() for x in inputs],'status':'pass'})
r=subprocess.run([str(pathlib.Path(a.sdk)/'bin/leanchecker'),'BackedRetention'],cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);(work/'kernel.log').write_bytes(r.stdout);assert r.returncode==0
(work/'result.json').write_text(json.dumps({'scope':'six fresh research leaves; no production/native build; original section-copy and geometric backing resources','runs':runs,'kernel_exit':r.returncode},indent=2)+'\n')
print(work/'result.json')
