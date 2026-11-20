"""Inspect the pinned PowerPC64 image after the public append through each executable."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile

parser=argparse.ArgumentParser(description=__doc__)
for arg in ("fixture","candidate","upstream"):
    parser.add_argument("--"+arg,type=Path,required=True)
a=parser.parse_args()
f, candidate, upstream=(p.resolve() for p in vars(a).values())
digest=lambda b:hashlib.sha256(b).hexdigest()
original=f.read_bytes()
assert digest(original)=="306b413d09dbdc99e2b86e1d6b0f0b0e5492a3a762a2b90739cc1b77c66eef74"
def decode(b):
    h=struct.unpack_from(">16sHHIQQQIHHHHHH",b)
    sh=[struct.unpack_from(">IIQQQQIIQQ",b,h[6]+i*h[11]) for i in range(h[12])]
    dyn=next(x for x in sh if x[1]==6)
    pool=sh[dyn[6]]
    rows=dict(struct.unpack_from(">QQ",b,j) for j in range(dyn[4],dyn[4]+dyn[5],16))
    start=pool[4]+rows[29]
    return pool,rows,b[start:b.index(0,start)],h
pool,rows,prior,h=decode(original)
p=pool[4]+rows[29]
source=original[:p]+b"\xff"+original[p+1:]
old=decode(source)[2]
result={}
with tempfile.TemporaryDirectory() as name:
    wd=Path(name)
    s=wd/"in";s.write_bytes(source)
    for name, tool in [("source",None),("upstream",upstream),("candidate",candidate)]:
        dst=wd/name
        if tool:
            subprocess.run([tool,"--add-rpath","tail","--output",dst,s],check=True)
            b=dst.read_bytes()
            assert subprocess.check_output([tool,"--print-rpath",dst])==old+b":tail\n"
        else:
            b=source
        sh,rows,path,header=decode(b)
        result[name]=dict(sha=digest(b),file_size=len(b),phoff=header[5],shoff=header[6],phnum=header[10],
            entry=header[4],pool_file=sh[4],pool_va=sh[3],pool_size=sh[5],dt_strtab=rows[5],dt_strsz=rows[10],
            runpath_offset=rows[29],runpath=path.hex(),old_text_complete_nul=b.count(old+b"\0"),
            old_prefix_occurrences=b.count(old),
            unique_Nix_store_refs=sorted({x.decode() for x in re.findall(rb'/nix/store/[0-9a-z]{32}-[a-zA-Z0-9.\-]+',b)}),
            old_pool_unchanged=b[pool[4]:pool[4]+pool[5]]==source[pool[4]:pool[4]+pool[5]])
    assert s.read_bytes()==source
print(json.dumps(result,indent=2))
