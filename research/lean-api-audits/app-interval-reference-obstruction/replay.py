from pathlib import Path
import argparse,subprocess,os
p=argparse.ArgumentParser();p.add_argument('--sdk',type=Path,required=True);p.add_argument('--imports',action='append',type=Path,required=True);p.add_argument('--stage',type=Path,required=True);p.add_argument('--source',type=Path);p.add_argument('--request',type=Path);a=p.parse_args();D=a.stage.resolve();D.mkdir(parents=True,exist_ok=True);H=Path(__file__).resolve().parent;e=os.environ.copy();e['LEAN_PATH']=':'.join(map(str,[D]+a.imports))
for n in ['AppIntervalContents','RefuseRetained','ExactAppCase']:
 (D/(n+'.lean')).write_bytes((H/(n+'.lean')).read_bytes());r=subprocess.run([a.sdk/'bin/lean','-DwarningAsError=true','-o',D/(n+'.olean'),D/(n+'.lean')],cwd=D,env=e,capture_output=True,text=True);(D/(n+'.log')).write_text(r.stdout+r.stderr);assert r.returncode==0,(n,r.stdout,r.stderr)
if a.source:
 assert a.request,'--request required with --source';(D/'Cases.lean').write_bytes((H/'Cases.lean').read_bytes());r=subprocess.run([a.sdk/'bin/lean','--run',D/'Cases.lean',a.source.resolve(),a.request.resolve()],cwd=D,env=e,capture_output=True,text=True);(D/'cases.log').write_text(r.stdout+r.stderr);assert r.returncode==0,r.stderr
print('three strict modules; optional actual caller controls completed' if a.source else 'three strict modules')
