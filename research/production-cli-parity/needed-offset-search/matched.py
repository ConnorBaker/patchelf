"""Interleave parent and candidate flag invocations on identical source/request pairs."""
import argparse,hashlib,json,resource,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ("previous","candidate","fixtures","out","ordinary"):p.add_argument("--"+k,required=True,type=Path)
a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
usage=lambda:sum(item for item in resource.getrusage(resource.RUSAGE_CHILDREN)[:2])
data=[]
for src in [a.ordinary,*[a.fixtures/f'in-{2**n}' for n in (13,14,15,16)]]:
 for wanted in ([b'alternate.so',b'ld-linux-aarch64.so.1'] if src==a.ordinary else [b'alternate.so']):
  rec={"file":src.name,"source":sha(src.read_bytes()),"query":wanted.decode(),"runs":[]};data.append(rec);digest=None
  for rep in range(3):
   for label in (['previous','candidate'] if rep!=1 else ['candidate','previous']):
    exe=getattr(a,label);dst=a.out/'result'
    t=time.perf_counter_ns();cpu=usage()
    r=subprocess.run([exe,'--replace-needed','libc.so.6',wanted,'--output',dst,src],check=True,capture_output=True)
    wall=time.perf_counter_ns()-t;cput=usage()-cpu
    out=dst.read_bytes();out_digest=sha(out)
    if digest is None:digest=out_digest
    assert digest==out_digest
    names=subprocess.check_output([exe,'--print-needed',dst]).splitlines()
    assert wanted in names and b'libc.so.6' not in names
    rec['runs'].append({"implementation":label,"wall_ns":wall,"child_cpu_ns":int(cput*1e9)})
  assert rec['source']==sha(src.read_bytes())
  rec.update(output=digest,needed=[x.decode() for x in names])
  (a.out/'matched.json').write_text(json.dumps(data,indent=2)+'\n')
