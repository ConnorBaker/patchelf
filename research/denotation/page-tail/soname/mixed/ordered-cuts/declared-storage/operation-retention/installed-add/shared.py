from pathlib import Path
import json,subprocess as sp,sys,os,tempfile,time
from concurrent.futures import ThreadPoolExecutor
from scan import h,geom
d=Path(__file__).resolve().parent
src=(d/'run.py').read_text().split('rows=list(enumerate')[0].replace("str(d/'upper')","str(d/'shared')")
ns={'__file__':__file__};exec(src,ns);lib,apis,env,lean=[ns[k] for k in ['lib','apis','env','lean']]
def go(i):
 row=json.loads((d/f'row-{i:02d}.json').read_text());src=Path(row['path']);before=h(src.read_bytes());assert before==row['sha']
 with tempfile.TemporaryDirectory(dir=d) as tmp:
  t=Path(tmp);provider=t/'libaudit917.so';provider.hardlink_to(d/'libaudit917.so');target=t/'out.so';target.write_bytes(b'unchanged-file');mtime=target.stat().st_mtime_ns
  if src.name=='libssl.so.3':(t/'libcrypto.so.3').symlink_to(src.parent/'libcrypto.so.3')
  start=time.monotonic();ps=sp.run([lean,'--run',d/'MainOnly.lean','--add-needed','$ORIGIN/libaudit917.so','--output',target,src],capture_output=True,env=env,timeout=600);val=target.read_bytes()
  result=dict(exit=ps.returncode,sha=h(val),stderr=ps.stderr.decode(),stdout=ps.stdout.decode(),seconds=round(time.monotonic()-start,3))
  if ps.returncode:result['sentinel']=val==b'unchanged-file' and mtime==target.stat().st_mtime_ns
  else:
   g=geom(val);result.update(observed=g,requested=all(len(row['source'][k])==len(g[k]) and all(b[0]==[[1,'$ORIGIN/libaudit917.so']]+a[0] for a,b in zip(row['source'][k],g[k])) for k in ['section','mapped']))
   if src.name in apis:result['call']=lib(target,apis[src.name])
  assert h(src.read_bytes())==before
 (d/f'shared-{i:02d}.json').write_text(json.dumps(result));print(i,result['exit'],result['sha']==row['editors']['old']['sha'],flush=True)
with ThreadPoolExecutor(2) as t:list(t.map(go,[i for i in range(42) if not (d/f'shared-{i:02d}.json').exists()]))
