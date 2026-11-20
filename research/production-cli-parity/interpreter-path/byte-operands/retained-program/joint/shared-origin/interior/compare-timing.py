"""Alternate ordinary CLI invocations on the same valid executable and sentinel destination."""
import argparse,json,os,time,subprocess,statistics,hashlib
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('source','before','after','out','qemu','sysroot'):p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args();a.out.mkdir()
guest=subprocess.run([a.qemu,'-L',a.sysroot,a.source],capture_output=True)
rows=[]
for i in range(7):
 for key in (('before','after') if i%2==0 else ('after','before')):
  dest=a.out/key;dest.write_bytes(b'sentinel');t=time.perf_counter()
  c=subprocess.run([getattr(a,key),'--set-interpreter',b'./'+b'p'*24+b'\xff','--output',dest,a.source],capture_output=True)
  sec=time.perf_counter()-t;assert c.returncode==1 and dest.read_bytes()==b'sentinel'
  rows.append(dict(trial=i,editor=key,seconds=sec,diagnostic=c.stderr.decode()))
assert guest.returncode==35
print(json.dumps(dict(size=a.source.stat().st_size,sha=hashlib.sha256(a.source.read_bytes()).hexdigest(),guest=guest.returncode,stdout=guest.stdout.hex(),runs=rows,medians={k:statistics.median(r['seconds'] for r in rows if r['editor']==k) for k in ('before','after')}),indent=2))
