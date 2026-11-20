"""Replay one immutable input through the normal caller and actual rereader."""
import argparse, hashlib, json, os, signal, subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for key in ('lake','mathlib','imports','sources','input','out'):
 p.add_argument('--'+key,type=Path,required=True)
p.add_argument('--sha256',required=True);p.add_argument('--text',required=True)
p.add_argument('--expect',choices=('accept','refuse'),default='accept');a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
raw=a.input.read_bytes();assert hashlib.sha256(raw).hexdigest()==a.sha256
src=a.out/'source';src.write_bytes(raw);mid=a.out/'middle';end=a.out/'removed'
env={k:os.environ[k] for k in ('HOME','PATH','TMPDIR','LD_LIBRARY_PATH','LEAN_SYSROOT') if k in os.environ};env['LEAN_PATH']=str(a.imports.resolve())
def run(module,args):
 cmd=[str(a.lake.resolve()),'env','lean','--run',str(a.sources.resolve()/module),*map(str,args)]
 proc=subprocess.Popen(cmd,cwd=a.mathlib,env=env,start_new_session=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
 try:stdout,stderr=proc.communicate(timeout=90)
 except subprocess.TimeoutExpired:
  os.killpg(proc.pid,signal.SIGKILL);proc.communicate();raise
 return {'command':cmd,'exit':proc.returncode,'stdout':stdout,'stderr':stderr}
r=[run('AdaptivePackagingMain.lean',[src,a.text,mid,end])]
assert (r[0]['exit']==0)==(a.expect=='accept'),r
if a.expect=='accept':
 r.append(run('PackagingObservationMain.lean',['compare',src,mid,end,a.text]));assert r[-1]['exit']==0,r
else:assert not mid.exists() and not end.exists()
assert src.read_bytes()==raw and a.input.read_bytes()==raw
report={'input_sha256':a.sha256,'request_utf8_hex':a.text.encode().hex(),'expected':a.expect,'runs':r,'outputs':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in (mid,end) if f.exists()}}
(a.out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
