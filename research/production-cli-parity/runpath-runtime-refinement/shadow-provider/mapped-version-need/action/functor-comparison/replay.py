import argparse,json,os,subprocess,hashlib
from pathlib import Path
p=argparse.ArgumentParser()
for n in ['lean','imports','out']:p.add_argument('--'+n,type=Path,required=True)
p.add_argument('--input',type=Path,action='append',default=[])
a=p.parse_args();a.out.mkdir();base=Path(__file__).resolve().parent;out=a.out.resolve();lean=a.lean.resolve();env=dict(os.environ,LEAN_PATH=str(out)+':'+str(a.imports.resolve()));records=[]
for name in ['Trial','Audit']:
 cmd=[str(lean),'-DwarningAsError=true','-DmaxHeartbeats=200000','-R',str(base),'-o',str(out/(name+'.olean')),str(base/(name+'.lean'))]
 r=subprocess.run(cmd,env=env,capture_output=True,text=True);(out/(name+'.log')).write_text(r.stdout+r.stderr);assert r.returncode==0,(name,r.stdout,r.stderr);records.append({'module':name,'exit':r.returncode})
cmd=[str(lean),'--run',str(base/'Controls.lean'),*[str(f.resolve()) for f in a.input]]
r=subprocess.run(cmd,env=env,capture_output=True,text=True);(out/'controls.log').write_text(r.stdout+r.stderr);assert r.returncode==0,(r.stdout,r.stderr)
(out/'result.json').write_text(json.dumps({'compile':records,'controls':r.stdout,'inputs':[{'sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'size':f.stat().st_size} for f in a.input]},indent=2)+'\n')
