"""Independent standalone-removal interventions on the current binary file."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
p=argparse.ArgumentParser()
for key in ("source","exe","prior","project","lake","loader","out"):
    p.add_argument("--"+key,type=Path,required=True)
a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
here=Path(__file__).resolve().parent
def run(args,cwd=None):
    return subprocess.run(args,cwd=cwd,capture_output=True,text=True,timeout=75)
def digest(b):return hashlib.sha256(b).hexdigest()
old=a.out/"prior-set"
new=a.out/"set"
original=a.source.read_bytes()
for exe,dst in [(a.prior,old),(a.exe,new)]:
    assert run([exe,"--set-rpath","libc.so.6","--output",dst,a.source]).returncode==0
b=old.read_bytes()
assert b==new.read_bytes() and a.source.read_bytes()==original
def at(fmt,i):return struct.unpack_from(fmt,b,i)[0]
ph=next(k for k in range(at("<Q",32),at("<Q",32)+56*at("<H",56),56) if at("<I",k)==2)
seg,va,n=[at("<Q",ph+k) for k in [8,16,32]]
stop=next(k for k in range(seg,seg+n,16) if at("<Q",k)==0)
tags={at("<Q",i):i for i in range(seg,stop,16)}
slot=tags[29]
assert slot+16==stop
sh=at("<Q",40)
sections=range(sh,sh+64*at("<H",60),64)
sym=next(k for k in sections if at("<I",k+4)==11)
sympos,symlen=at("<Q",sym+24),at("<Q",sym+32)
pairs=[]
records={}
for label in ["ordinary","first-path","changed-name","two-paths","symbol-conflict"]:
    src=a.out/label
    c=bytearray(b)
    if label=="first-path":
        c[seg:seg+16],c[slot:slot+16]=b[slot:slot+16],b[seg:seg+16]
    if label=="changed-name":
        i=next(i for i in range(1,symlen//24) if at("<I",sympos+24*i)!=0)
        struct.pack_into("<I",c,sympos+24*i,0)
    if label=="two-paths":
        assert at("<Q",stop+16)==0
        struct.pack_into("<QQ",c,stop,15,at("<Q",slot+8))
    if label=="symbol-conflict":
        addr=va+slot-seg
        struct.pack_into("<Q",c,tags[6]+8,addr)
        for f,v in [(16,addr),(24,slot),(32,24)]:
            struct.pack_into("<Q",c,sym+f,v)
    src.write_bytes(c)
    dst=a.out/(label+"-removed")
    dst.write_bytes(b"retained")
    r=run([a.exe,"--remove-rpath","--output",dst,src])
    assert src.read_bytes()==c
    rec=dict(source=digest(c),status=r.returncode,diagnostic=r.stderr.strip(),output=digest(dst.read_bytes()))
    records[label]=rec
    if label=="symbol-conflict":
        assert r.returncode==1 and dst.read_bytes()==b"retained",rec
        continue
    assert r.returncode==0,rec
    second=a.out/(label+"-again")
    probe=run([a.exe,"--remove-rpath","--output",second,dst])
    assert probe.returncode==0 and dst.read_bytes()==second.read_bytes()
    pairs.extend([src,dst,dst,second])
    if label=="ordinary":
        native=run([a.loader,dst,"--version"])
        assert native.returncode==0 and b"apt " in native.stdout.encode(),native
        rec["native"]=native.stdout.strip()
obs=run([a.lake,"env","lean","--run",here/"Current.lean",*pairs],a.project)
assert obs.returncode==0,(obs.stdout,obs.stderr)
(a.out/"results.json").write_text(json.dumps(dict(controls=records,observations=obs.stdout.splitlines()),indent=2)+"\n")
