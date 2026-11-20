"""Keep a versioned library's executable code and symbol roots low while varying its VERNEED address."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("editor",type=Path)
p.add_argument("output",type=Path)
a=p.parse_args()
d=a.output.resolve()
d.mkdir(exist_ok=False)
(d/"old").mkdir()
(d/"new").mkdir()
(d/"api.c").write_text("int api(void) { return 73; }\n")
(d/"consumer.c").write_text("extern int api(void);\nint answer(void) { return api(); }\n")
(d/"api.map").write_text("VERS_1 { global: api; local: *; };\n")
def cc(*args):
    subprocess.run(["cc","-fuse-ld=bfd","-nostdlib","-shared","-fPIC",*args],cwd=d,check=True)
cc("api.c","-Wl,-soname,libhiapi.so,--version-script,api.map","-o","old/libhiapi.so")
(d/"new/libhiapi.so").symlink_to("../old/libhiapi.so")
cc("consumer.c","-Lold","-lhiapi","-Wl,-soname,libconsumer.so,-rpath,$ORIGIN/old,-Ttext-segment,0x10000,--build-id","-o","consumer.so")
buf=(d/"consumer.so").read_bytes()
ph,sh=struct.unpack_from("<QQ",buf,32)
ps,pn,ss,sn=struct.unpack_from("<HHHH",buf,54)
slots=[struct.unpack_from("<II6Q",buf,ph+i*ps)for i in range(pn)]
secs=[struct.unpack_from("<II4QII2Q",buf,sh+i*ss)for i in range(sn)]
sec,=[i for i,x in enumerate(secs)if x[1]==0x6ffffffe]
idx,=[i for i,x in enumerate(slots)if x[0]==4]
dyn,=[x for x in slots if x[0]==2]
ent,=[i for i in range(dyn[2],dyn[2]+dyn[5],16) if struct.unpack_from("<Q",buf,i)[0]==0x6ffffffe]
s=secs[sec]
pos=((len(buf)+65535)//65536)*65536
report={}
for va in (0x60000,0x100000000):
    b=bytearray(buf)
    b.extend(bytes(pos-len(b)))
    b.extend(buf[s[4]:s[4]+s[5]])
    # Use the same spare program-header cell and identical final file offset.
    struct.pack_into("<II6Q",b,ph+idx*ps,1,4,pos,va,va,s[5],s[5],65536)
    struct.pack_into("<QQ",b,sh+sec*ss+16,va,pos)
    struct.pack_into("<Q",b,ent+8,va)
    f=d/f"ver-{va:x}.so"
    f.write_bytes(b)
    out=d/f"ver-{va:x}-target.so"
    cmd=subprocess.run([a.editor,"--set-rpath","$ORIGIN/new","--output",out,f],capture_output=True)
    def run(file):
        x=subprocess.check_output([sys.executable,"-c","import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).answer())",file],text=True)
        return int(x.strip())
    row=dict(source=hashlib.sha256(b).hexdigest(),before=run(f),rc=cmd.returncode,error=cmd.stderr.decode())
    if cmd.returncode==0:
        row.update(after=run(out),output=hashlib.sha256(out.read_bytes()).hexdigest(),
                   path=subprocess.check_output([a.editor,"--print-rpath",out],text=True).strip())
    report[hex(va)]=row
print(json.dumps(report,indent=2))
