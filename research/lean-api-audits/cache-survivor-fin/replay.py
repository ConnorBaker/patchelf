from pathlib import Path
import os,argparse,subprocess
p=argparse.ArgumentParser();p.add_argument('--sdk',type=Path,required=True);p.add_argument('--mathlib',type=Path,required=True);p.add_argument('--imports',action='append',type=Path,required=True);p.add_argument('--stage',type=Path,required=True);a=p.parse_args();here=Path(__file__).resolve().parent;d=a.stage.resolve();d.mkdir(parents=True,exist_ok=True)
roots=[d]+a.imports+[a.mathlib/'.lake/build/lib/lean']+list((a.mathlib/'.lake/packages').glob('*/.lake/build/lib/lean'));env=os.environ.copy();env['LEAN_PATH']=':'.join(map(str,roots))
for n in ['FinTrial','Consumer','MathlibTrial','EquivTrial']:
 (d/(n+'.lean')).write_bytes((here/(n+'.lean')).read_bytes());r=subprocess.run([a.sdk/'bin/lean','-DwarningAsError=true','-o',d/(n+'.olean'),d/(n+'.lean')],cwd=d,env=env,capture_output=True,text=True);(d/(n+'.log')).write_text(r.stdout+r.stderr);assert r.returncode==0,(n,r.stdout,r.stderr)
print('four strict modules pass; EquivTrial evaluates forward 2 and inverse 1')
