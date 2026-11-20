"""Move SONAME onto and away from a live version spelling; exercise both consumers."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser()
for name in ("library","editor","upstream","client","version-client","qemu","glibc","work"):
    p.add_argument("--"+name,type=Path,required=True)
a = p.parse_args()
a.work.mkdir()
digest = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()

def refs(path):
    data = path.read_bytes()
    base = struct.unpack_from("<I",data,28)[0]
    stride, count = struct.unpack_from("<HH",data,42)
    ph = [struct.unpack_from("<8I",data,base+i*stride) for i in range(count)]
    def at(addr, size):
        pos, = [r[1]+addr-r[2] for r in ph if r[0]==1 and r[2]<=addr and addr+size<=r[2]+r[4]]
        return pos
    dyn, = [r for r in ph if r[0]==2]
    start = at(dyn[2],dyn[4])
    table = {}
    for i in range(start,start+dyn[4],8):
        tag, value = struct.unpack_from("<II",data,i)
        if tag==0:
            break
        table[tag] = value
    pool = at(table[5],table[10])
    addr = table[0x6ffffffc]
    for _ in range(table[0x6ffffffd]):
        pos = at(addr,20)
        aux, stride = struct.unpack_from("<II",data,pos+12)
        name = struct.unpack_from("<I",data,at(addr+aux,8))[0]
        if data[pool+name:data.index(0,pool+name,pool+table[10])] == b"ZLIB_1.2.0":
            return {"soname_index":table[14],"definition_name_index":name}
        addr += stride
    raise ValueError("missing version definition")

def guest(client,path,name):
    r = subprocess.run([a.qemu,a.glibc/"ld-linux-armhf.so.3","--library-path",a.glibc,
                        client,path.resolve(),name],capture_output=True)
    return dict(status=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode().strip())

cases = {}
for key, editor in (("lean",a.editor),("upstream",a.upstream)):
    old = a.library
    steps = []
    for i,name in enumerate(("libz.so.1","ZLIB_1.2.0","libz-0123456789abcdef.so.1","ZLIB_1.2.0")):
        out = a.work/(key+str(i)+".so")
        subprocess.run([editor,"--set-soname",name,"--output",out,old],check=True)
        steps.append(dict(name=name,output=digest(out),indices=refs(out),handle=guest(a.client,out,name),
                          versions={v:guest(a.version_client,out,v) for v in ("ZLIB_1.2.0","ZLIB_1.2.9")}))
        old = out
    cases[key]=steps
print(json.dumps(dict(editor=digest(a.editor),upstream=digest(a.upstream),source=digest(a.library),
                      client=digest(a.client),version_client=digest(a.version_client),cases=cases),indent=2))
