"""Self-clean fresh source/kernel replay; no product/native build."""
from pathlib import Path
import argparse,gzip,hashlib,json,os,subprocess,tempfile
p=argparse.ArgumentParser();p.add_argument('--repo',required=True,type=Path);p.add_argument('--sdk',required=True,type=Path);p.add_argument('--out',type=Path);a=p.parse_args();H=Path(__file__).resolve().parent;j=json.load(gzip.open(H.parent/'wire-bindings.json.gz'));sha=lambda b:hashlib.sha256(b).hexdigest();logs=[]
with tempfile.TemporaryDirectory(prefix='section-wire-replay-',dir='/dev/shm')as name:
 d=Path(name);env=dict(os.environ,LEAN_PATH=str(d),PATH=str(a.sdk/'bin')+':'+os.environ['PATH']);order=[]
 def visit(n):
  if n in order:return
  for x in j['modules'][n]['direct']:visit(x)
  order.append(n)
 visit('WireValidation')
 for n in order:
  r=j['modules'][n];rel=Path(n.replace('.','/')+'.lean');dest=d/rel;dest.parent.mkdir(parents=True,exist_ok=True)
  data=(H.parent/rel).read_bytes()if not n.startswith('Patchelf.')else subprocess.check_output(['git','-C',str(a.repo),'show',j['product']+':lean/'+str(rel)])
  assert sha(data)==r['source'],n;dest.write_bytes(data)
  q=subprocess.run([a.sdk/'bin/lean','-o',rel.with_suffix('.olean'),rel],cwd=d,env=env,capture_output=True,text=True);logs.append(dict(module=n,exit=q.returncode,stdout=q.stdout,stderr=q.stderr));assert q.returncode==0,logs[-1]
 for n in ['FiniteTyped','WireValidation']:
  q=subprocess.run([a.sdk/'bin/leanchecker',n],cwd=d,env=env,capture_output=True,text=True);logs.append(dict(kernel=n,exit=q.returncode,stdout=q.stdout,stderr=q.stderr));assert q.returncode==0,logs[-1]
 result=dict(product=j['product'],summary=j['summary'],freshSources=len(order),checks=logs,selfClean=True)
if a.out:a.out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items()if k!='checks'}))
