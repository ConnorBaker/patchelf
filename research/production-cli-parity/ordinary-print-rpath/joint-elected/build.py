"""Rebuild the extra Lean proof consumers on the verified joined research baseline."""
import argparse, gzip, hashlib, json, os, shutil, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('sdk','baseline','out'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();here=Path(__file__).resolve().parent
sdk=a.sdk.resolve(); old=a.baseline.resolve(); out=a.out.resolve();out.mkdir()
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
ledger=json.loads(gzip.decompress((here/'evidence'/'modules.json.gz').read_bytes()))
env=os.environ.copy();env['LEAN_PATH']=str(out)
for m,d in ledger['parent'].items():
 for suffix,h in d.items():
  f=old/'olean'/(m+suffix)
  if sha(f)!=h: raise RuntimeError(f"parent artifact differs: {m}{suffix}")
  to=out/(m+suffix);to.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(f,to)
for item in ledger['new']:
 m=item['module'];f=here/'source'/(m+'.lean')
 if not f.is_file(): f=old/'src'/(m+'.lean')
 if sha(f)!=item['source']:raise RuntimeError(f"source differs: {m}")
 found=subprocess.check_output([sdk/'bin/lean','--deps',f],env=env,text=True).splitlines()
 project=[str(Path(u).relative_to(out).with_suffix('')) for u in found if Path(u).is_relative_to(out)]
 if project!=item['imports']:raise RuntimeError(f"compiler dependencies differ: {m}")
 subprocess.run([sdk/'bin/lean','-j1','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',out/(m+'.olean'),f.name],cwd=f.parent,env=env,check=True)
 if sha(out/(m+'.olean'))!=item['olean']:raise RuntimeError(f"compiled artifact differs: {m}")
print('public source qualifier and ordinary command equations verified')
