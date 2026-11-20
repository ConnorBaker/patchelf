"""Isolate normal publication's retained effective DT_RELA observation."""
import argparse
from pathlib import Path
import json
import struct
import subprocess
import hashlib
p=argparse.ArgumentParser()
for k in ("input","exe","project","lake","out"):
    p.add_argument("--"+k,type=Path,required=True)
a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
b=a.input.read_bytes()
here=Path(__file__).resolve().parent
def u(fmt,idx):return struct.unpack_from(fmt,b,idx)[0]
d=next(x for x in range(u("<Q",32),u("<Q",32)+56*u("<H",56),56) if u("<I",x)==2)
off,va,size=[u("<Q",d+i) for i in [8,16,32]]
stop=next(i for i in range(off,off+size,16) if not u("<Q",i))
tags={u("<Q",i):i+8 for i in range(off,stop,16)}
res=[]
for step in [0,16]:
    data=bytearray(b)
    for tag,v in [(7,va+stop-off+step),(8,24),(0x6ffffff9,0)]:
        struct.pack_into("<Q",data,tags[tag],v)
    s=a.out/("source"+str(step));s.write_bytes(data)
    def run(args,cwd=None):
        return subprocess.run(args,cwd=cwd,capture_output=True,text=True,timeout=40)
    w=run([a.lake,"env","lean","--run",here/"Original.lean",s,"libc.so.6"],a.project)
    g=run([a.lake,"env","lean","--run",here/"FlagGates.lean",s],a.project)
    assert w.returncode==g.returncode==0 and g.stdout.count("parsed and validated")==2
    out=a.out/("dest"+str(step));out.write_bytes(b"unchanged")
    r=run([a.exe,"--set-rpath","libc.so.6","--output",out,s])
    assert (r.returncode==0)==(step==16)
    assert step!=0 or ("path edit changes runtime relocations" in r.stderr and out.read_bytes()==b"unchanged")
    res.append(dict(delta=step,source=hashlib.sha256(data).hexdigest(),selectedRecord=bytes(data[stop+step:stop+step+24]).hex(),
        originalWitness=w.stdout.splitlines()[-1],validation=g.stdout.splitlines(),status=r.returncode,error=r.stderr.strip(),
        destination=hashlib.sha256(out.read_bytes()).hexdigest()))
(a.out/"results.json").write_text(json.dumps(res,indent=2)+"\n")
