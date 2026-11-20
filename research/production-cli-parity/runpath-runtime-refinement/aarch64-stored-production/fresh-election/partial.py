"""Change only the common DYNAMIC byte capacity and compare three public setters."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

ap = argparse.ArgumentParser()
for arg in ("source","stored","trial","fixed","out"):
    ap.add_argument("--"+arg,type=Path,required=True)
a = ap.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
b = a.source.read_bytes()
def at(fmt,off): return struct.unpack_from(fmt,b,off)[0]
dynamic = next(k for i in range(at("<H",56)) if at("<I",k:=at("<Q",32)+56*i)==2)
section = next(k for i in range(at("<H",60)) if at("<I",(k:=at("<Q",40)+64*i)+4)==6)
cases = []
for delta in [-1,0,1]:
    data = bytearray(b)
    for k in [dynamic+32,dynamic+40,section+32]:
        struct.pack_into("<Q",data,k,at("<Q",k)+delta)
    src = a.out/("source"+str(delta))
    src.write_bytes(data)
    for name in ["stored","trial","fixed"]:
        dst = a.out/(name+str(delta))
        dst.write_bytes(b"unchanged")
        result = subprocess.run([getattr(a,name),"--set-rpath","libc.so.6","--output",dst,src],capture_output=True)
        success = delta == 0 or name == "trial"
        assert (result.returncode == 0) == success
        assert success or dst.read_bytes() == b"unchanged"
        cases.append(dict(delta=delta,consumer=name,status=result.returncode,
            source=hashlib.sha256(data).hexdigest(),destination=hashlib.sha256(dst.read_bytes()).hexdigest()))
(a.out/"results.json").write_text(json.dumps(cases,indent=2)+"\n")
