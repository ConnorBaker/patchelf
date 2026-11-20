"""Probe long matching and rejecting requests, including NUL-dense string-table tails."""
from pathlib import Path
import argparse,hashlib,json,resource,subprocess,tempfile,time
p=argparse.ArgumentParser(description=__doc__)
for k in ("probe","upstream","out","source"):p.add_argument("--"+k,required=True,type=Path)
a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True)
work=Path(tempfile.mkdtemp(dir=a.out));rows=[]
sha=lambda b:hashlib.sha256(b).hexdigest()
for n in (8192,16384,32768,65536):
 for kind in ("long-suffix","dense-first","dense-late"):
  f=work/(str(n)+kind)
  val=b'q'*n if kind=="long-suffix" else b'q'*n+b'z'*n
  if len(val)>120000:continue
  subprocess.run([a.upstream,"--set-rpath",val,"--output",f,a.source],check=True)
  if kind.startswith("dense"):
   data=f.read_bytes(); assert data.count(val+b'\0')==1
   f.write_bytes(data.replace(val+b'\0',b'q'*n+bytes(n+1)))
  wanted=b'q'*n if kind=="long-suffix" else (b'x'*n if kind=="dense-first" else b'q'*(n-1)+b'x')
  t=time.monotonic_ns()
  try:
   r=subprocess.run([a.probe,f,wanted],capture_output=True,text=True,timeout=3,
                    preexec_fn=lambda:resource.setrlimit(resource.RLIMIT_CORE,(0,0)))
   result={"exit":r.returncode}
   if r.returncode==0:
    raw,stats=r.stdout.strip().splitlines();result.update(index=raw,search_ns=int(stats.split()[-1]));assert (raw!='none')==(kind=='long-suffix')
   else:result.update(stderr=r.stderr.strip())
  except subprocess.TimeoutExpired:result={"timeout_s":3}
  rows.append(dict(n=n,kind=kind,source=sha(f.read_bytes()),elapsed_ns=time.monotonic_ns()-t,**result))
  (a.out/(a.probe.name+".json")).write_text(json.dumps(rows,indent=2)+'\n')
