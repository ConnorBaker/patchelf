import os,sys,time,subprocess,json,hashlib,statistics
from pathlib import Path
w,sdk=map(Path,sys.argv[1:]);r={}
for n in (0,2048,16384,131072,1048576):
 outcomes=[]
 for tree in ('complete','scoped','scoped','complete'):
  dst=w/f'vm-{n}';dst.write_bytes(b'sentinel');t=time.perf_counter()
  args=[sdk/'lean','-DwarningAsError=true','--run',w/'MainOnly.lean','--force-rpath','--set-rpath','$ORIGIN/../lib/long-directory-name','--output',dst,w/f'i{n}']
  resp=subprocess.run(args,cwd=w,env=os.environ|{'LEAN_PATH':str(w/tree),'PATH':str(sdk)+':'+os.environ['PATH']},capture_output=True,timeout=16)
  elapsed=time.perf_counter()-t
  assert resp.returncode==0,(tree,n,resp.stderr,resp.stdout)
  assert dst.read_bytes()==(w/f'o{n}').read_bytes()
  outcomes.append((tree,round(elapsed,5)))
 r[n]=outcomes;print(n,outcomes,flush=True)
(w/'whole-vm.json').write_text(json.dumps(r,indent=2))
