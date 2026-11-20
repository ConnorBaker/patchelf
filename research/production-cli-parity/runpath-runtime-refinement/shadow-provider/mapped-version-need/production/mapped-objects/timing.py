"""Interleaved fresh ordinary processes; wall time includes startup, parsing and output."""
import sys,os,tempfile,time,statistics,json,hashlib
from pathlib import Path
cases,old,new=map(Path,sys.argv[1:]);out={}
def file_hash(path):
 digest=hashlib.sha256()
 with path.open('rb') as f:
  while block:=f.read(65536): digest.update(block)
 return digest.hexdigest()

with tempfile.TemporaryDirectory() as tmp:
 for key in ('same-provider','shadow-provider'):
  src=cases/key;trials={};binaries=[old,new]
  for i in range(13):
   for exe in binaries[::1 if i%2 else -1]:
    target=Path(tmp)/key
    start=time.monotonic_ns()
    pid=os.posix_spawn(str(exe),list(map(str,[exe,'--replace-needed','libchoice.so','other.so','--output',target,src])),{'PATH':'/usr/bin:/bin','LC_ALL':'C'})
    _,status,usage=os.wait4(pid,0);dt=time.monotonic_ns()-start
    assert os.waitstatus_to_exitcode(status)==0
    if i>=3:trials.setdefault(str(exe),[]).append([dt,usage.ru_maxrss,hashlib.sha256(target.read_bytes()).hexdigest()])
  out[key]=[dict(editor=file_hash(e),wall_ms=[round(t/1e6,2) for t,_,_ in trials[str(e)]],median_rss_kib=statistics.median([rss for _,rss,_ in trials[str(e)]]),target=trials[str(e)][0][2]) for e in binaries]
print(json.dumps(out,indent=2))
