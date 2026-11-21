import json,gzip,graphlib,hashlib,subprocess,os,sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
def run(w,old,records,sdk):
 old=json.load(gzip.open(old));new=json.load(gzip.open(records));order=graphlib.TopologicalSorter({n:r['imports'] for n,r in new.items()});order.prepare();changed=set()
 def compile(n):
  p=Path(*n.split('.'))
  for ext in ['.olean','.olean.private','.olean.server','.ir']:(w/p).with_suffix(ext).unlink(missing_ok=True)
  a=subprocess.run([sdk,'-DwarningAsError=true','-o',str(p.with_suffix('.olean')),str(p.with_suffix('.lean'))],cwd=w,env=dict(os.environ,LEAN_PATH=str(w)),capture_output=True)
  print(n,a.returncode,(a.stdout+a.stderr).decode(),flush=True)
  if a.returncode:raise RuntimeError(n)
 with ThreadPoolExecutor(3) as pool:
  while order.is_active():
   ready=order.get_ready();todo=[n for n in ready if n not in old or new[n]['source']!=old[n]['source'] or changed.intersection(new[n]['imports']) or set(old[n]['direct'])!=set(new[n]['imports'])]
   list(pool.map(compile,todo));changed.update(todo);order.done(*ready)
 return len(changed)
if __name__=='__main__':print('full affected reverse',run(Path(sys.argv[1]).resolve(),sys.argv[2],sys.argv[3],'lean'))
