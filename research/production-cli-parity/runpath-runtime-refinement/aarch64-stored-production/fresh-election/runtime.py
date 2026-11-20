"""Separate glibc application behavior from the complete-row admission policy."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

p=argparse.ArgumentParser()
p.add_argument("partial",type=Path)
p.add_argument("--loader",type=Path,required=True)
p.add_argument("--out",type=Path,required=True)
a=p.parse_args()

def names(b):
    def at(fmt,n): return struct.unpack_from(fmt,b,n)[0]
    heads=[at("<Q",32)+i*at("<H",54) for i in range(at("<H",56))]
    row=next(h for h in heads if at("<I",h)==2)
    pos,size=at("<Q",row+8),at("<Q",row+32)
    rs=[]
    for i in range(size//16):
        tag,val=struct.unpack_from("<QQ",b,pos+16*i)
        if tag==0: break
        rs.append((tag,val))
    else: raise ValueError("no complete terminator")
    def select(k):
        [v]=[v for t,v in rs if t==k]
        return v
    ptr=select(5)
    length=select(10)
    [pool]=[at("<Q",h+8)+ptr-at("<Q",h+16) for h in heads if at("<I",h)==1 and at("<Q",h+16)<=ptr and ptr+length<=at("<Q",h+16)+at("<Q",h+32)]
    def text(off):
        assert 0<=off<length
        return b[pool+off:b.index(0,pool+off,pool+length)].decode()
    return [(t,text(v)) for t,v in rs if t in [1,14,15,29]]
results=[]
reference=names((a.partial/"source0").read_bytes())
for delta in [-1,0,1]:
    for role in ["source","trial"]+(["stored","fixed"] if delta==0 else []):
        case=a.partial/(role+str(delta));b=case.read_bytes()
        refs=names(b)
        expect=reference if role=="source" else reference+[(29,"libc.so.6")]
        assert refs==expect,(case,refs)
        run=subprocess.run([a.loader,case,"--version"],capture_output=True,timeout=10)
        assert run.returncode==0 and b"apt " in run.stdout,(case,run.stderr)
        results.append(dict(capacityDelta=delta,role=role,refs=refs,sha256=hashlib.sha256(b).hexdigest(),native=run.stdout.decode().strip()))
a.out.write_text(json.dumps(results,indent=2)+"\n")
