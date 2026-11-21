from pathlib import Path
import os,sys,gzip,json,hashlib,subprocess as sp
d=Path(__file__).parent;h=Path((d/'historical').read_text().strip());w=d/'sources/cache/joined';lower=(d/'lower').resolve();S=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'; env=os.environ|{'LEAN_PATH':str(w)+':'+str(lower),'PATH':str(S)+':'+os.environ['PATH']}
rows=json.load(gzip.open(h/'cache/bindings.json.gz'));base=json.load(gzip.open(h/'lower.json.gz'));done={}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def go(n):
 if n in done:return
 r=rows[n];src=Path(*n.split('.')).with_suffix('.lean');deps=r['direct']
 for dep in deps:go(dep)
 origin=lower if n in base else w
 srcAbs=origin/src;digest=sha(srcAbs)
 if n not in base:
  assert digest==r['source'],n
  p=sp.run([S/'lean','-s','131072','-DwarningAsError=true','-o',src.with_suffix('.olean'),src],cwd=w,env=env,stdout=sp.PIPE,stderr=sp.STDOUT)
  if p.returncode:print(n,p.stdout.decode(),flush=True);sys.exit(1)
  print(n,flush=True)
 direct={}
 for line in sp.check_output([S/'lean','--deps',srcAbs],cwd=origin,env=env,text=True).splitlines():
  p=Path(line).resolve()
  for t in [w,lower]:
   if p.is_relative_to(t):direct['.'.join(p.relative_to(t).with_suffix('').parts)]=sha(p)
 assert set(direct)==set(deps),n
 for k,v in direct.items():assert done[k]['olean']==v
 done[n]={'source':digest,'olean':sha(srcAbs.with_suffix('.olean')),'direct':direct}
for n in rows:go(n)
sp.run([S/'leanchecker','OrdinaryCacheSource'],cwd=w,env=env,check=True)
(d/'cache-bindings.json.gz').write_bytes(gzip.compress(json.dumps(done,sort_keys=True).encode(),mtime=0))
