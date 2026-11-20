"""Compile the archived trial using a source-consistent existing project prefix."""
import argparse,os,pathlib,subprocess
p=argparse.ArgumentParser();p.add_argument('--lean',type=pathlib.Path,required=True);p.add_argument('--imports',type=pathlib.Path,required=True);p.add_argument('--out',type=pathlib.Path,required=True);a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=False);src=pathlib.Path(__file__).resolve().parent
env=dict(os.environ,LEAN_PATH=str(a.out.resolve())+os.pathsep+str(a.imports.resolve()))
for name in ['HeaderSharing','RootAllOwnedAudit']:
  cmd=[str(a.lean.resolve()),'-DwarningAsError=true','-DmaxHeartbeats=200000','-R',str(src)]
  if name=='HeaderSharing':cmd+=['-o',str(a.out.resolve()/(name+'.olean'))]
  cmd+=[str(src/(name+'.lean'))]
  r=subprocess.run(cmd,env=env,capture_output=True,text=True);(a.out/(name+'.log')).write_text(r.stdout+r.stderr);r.check_returncode()
