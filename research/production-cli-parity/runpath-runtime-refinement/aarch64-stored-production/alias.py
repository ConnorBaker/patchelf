"""Put a singleton runtime DYNSYM over the first DT_NULL to test byte authority."""
import argparse
from pathlib import Path
import struct
import subprocess
import json

ap=argparse.ArgumentParser()
for key in ("original","candidate","lean-project","lake","out"):
    ap.add_argument("--"+key,type=Path,required=True)
a=ap.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
b=bytearray(a.original.read_bytes())
def u(fmt,at):
    return struct.unpack_from(fmt,b,at)[0]
heads=[u("<Q",40)+64*i for i in range(u("<H",60))]
sym=next(i for i in heads if u("<I",i+4)==11)
dyn=next(i for i in heads if u("<I",i+4)==6)
off,base,size=(u("<Q",dyn+f) for f in (24,16,32))
slot=next(x for x in range(off,off+size,16) if u("<Q",x)==0)
ptr=next(x for x in range(off,slot,16) if u("<Q",x)==6)
va=base+slot-off
struct.pack_into("<Q",b,ptr+8,va)
for f,value in [(16,va),(24,slot),(32,24)]:
    struct.pack_into("<Q",b,sym+f,value)
src=a.out/"source"
src.write_bytes(b)
# This is the exact ordinary success's three changed bytes on bluetooth.
pool=next(x for x in heads if x==heads[u("<I",sym+40)])
start=u("<Q",pool+24)
text=b"libc.so.6"
index=b.index(text+b"\0",start,start+u("<Q",pool+32))-start
struct.pack_into("<QQ",b,slot,29,index)
unchecked=a.out/"unchecked"
unchecked.write_bytes(b)
dest=a.out/"sentinel"
dest.write_bytes(b"unchanged")
r=subprocess.run([a.candidate,"--set-rpath",text.decode(),"--output",dest,src],capture_output=True)
assert r.returncode==1 and dest.read_bytes()==b"unchanged"
q=subprocess.run([a.lake,"env","lean","--run",Path(__file__).resolve().parent/"Names.lean",src,unchecked],cwd=a.lean_project,capture_output=True)
assert q.returncode==0 and b"1 1 false" in q.stdout,(q.stdout,q.stderr)
(a.out/"result.json").write_text(json.dumps(dict(candidateStatus=r.returncode,sentinel=True,
    uncheckedNames=q.stdout.decode().strip(),byteSlot=slot,vaddr=va,index=index),indent=2)+"\n")
