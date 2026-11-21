from pathlib import Path
import argparse,hashlib,json,os,subprocess
p=argparse.ArgumentParser();p.add_argument('stage',type=Path);p.add_argument('lean',type=Path);a=p.parse_args();d=a.stage;f=d/'cases'
pred=json.loads((f/'cases.json').read_text())['candidate']; results={}
def run(cmd):return subprocess.run(list(map(str,cmd)),cwd=f,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
def digest(path):return hashlib.file_digest(path.open('rb'),'sha256').hexdigest()
want='/nonexistent:$ORIGIN/libs'
for i,n in enumerate(['free','occupied','missing']):
 src=f/n;original=src.read_bytes();previous=pred[i];assert digest(src)==previous['src']
 row=results[n]={};out=f/'case-output';out.unlink(missing_ok=True)
 q=subprocess.run([a.lean,'--run',f/'Cases.lean',src],cwd=f,capture_output=True,text=True,env=dict(os.environ,LEAN_PATH=str(d/'product/lean/.lake/build/lib/lean')))
 assert q.returncode==0 and q.stdout.splitlines()==previous['lines'],q
 row['lower']={'observed':q.stdout.splitlines(),'output':digest(out) if out.exists() else None};assert row['lower']['output']==previous['out']
 for tag in ['previous','candidate','reference']:
  editor=d/tag;dst=f/'published';dst.write_bytes(b'sentinel');dst.chmod(0o640)
  proc=run([editor,'--force-rpath','--set-rpath',want,'--output',dst,src])
  rr=row[tag]=dict(status=proc.returncode,stderr=proc.stderr.decode(),stdout=proc.stdout.decode(),digest=digest(dst),sourceUnchanged=src.read_bytes()==original)
  assert rr['sourceUnchanged']
  if proc.returncode:
   rr['sentinelMode']=(dst.read_bytes()==b'sentinel' and dst.stat().st_mode&511==0o640)
  else:
   obs=run([editor,'--print-rpath',dst]);rr['print']=[obs.returncode,obs.stdout.decode(),obs.stderr.decode()];rr['size']=dst.stat().st_size
   assert obs.returncode==0 and obs.stdout==want.encode()+b'\n'
 assert row['candidate']==row['previous']
 if n=='missing':
  assert row['candidate']['status']!=0 and row['candidate']['sentinelMode']
 else:
  assert row['candidate']['digest']==row['lower']['output'] and row['candidate']['status']==0
(f/'native.json').write_text(json.dumps(results,indent=2)+'\n')
