"""Exercise registered extended string tags on the stored native public route."""
import argparse, hashlib, json, struct, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ("source","editor","work"): p.add_argument("--"+k,type=Path,required=True)
a=p.parse_args()
raw=a.source.read_bytes()
assert raw[:6]==b"\x7fELF\x02\x01"
u=lambda fmt,buf,off:struct.unpack_from("<"+fmt,buf,off)
ph,=u("Q",raw,32); stride,n=u("HH",raw,54)
phs=[u("IIQQQQQQ",raw,ph+i*stride) for i in range(n)]
dyn,=[(r[2],r[5]) for r in phs if r[0]==2]
rows=[(t,v,pos) for pos in range(dyn[0],sum(dyn),16) for t,v in [u("QQ",raw,pos)]]
debug,=[pos for t,v,pos in rows if t==21]
index=next(v for t,v,pos in rows if t==1)
size,=[v for t,v,pos in rows if t==10]
a.work.mkdir(exist_ok=False)
records=[]
for tag in [0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff]:
 for label,idx in [("name",index),("outside",size)]:
  d=a.work/(str(tag)+"-"+label); d.mkdir(); b=bytearray(raw); struct.pack_into("<QQ",b,debug,tag,idx)
  s=d/"source"; s.write_bytes(b); o=d/"candidate-set"
  cmd=[a.editor,"--set-rpath","libc.so.6","--output",o,s]; r=subprocess.run(cmd,capture_output=True)
  assert s.read_bytes()==b and r.returncode==0 and o.exists(), (cmd,r.stderr)
  records.append([d.name,hashlib.sha256(b).hexdigest(),hashlib.sha256(o.read_bytes()).hexdigest()])
print(json.dumps(records,indent=2))
