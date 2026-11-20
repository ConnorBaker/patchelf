"""Test independent symbol-content and GNU version-index users of the changed DT_STRSZ word."""
import argparse
from pathlib import Path
import struct
import subprocess
import json
import tempfile
from check import fixtures, sha, run_loader

p=argparse.ArgumentParser(description=__doc__)
for opt in ("fixtures","candidate","upstream","qemu","loader","out"):
    p.add_argument("--"+opt, required=True,type=Path)
p.add_argument("--expect",choices=["refusal","conflict","short-only"],required=True)
a=p.parse_args()
a.out.mkdir(exist_ok=True,parents=True)
d=Path(tempfile.mkdtemp(dir=a.out.resolve()))
plain=(a.fixtures/"libtest.so").read_bytes()
g,_=fixtures(a.fixtures)
main=d/"main"; main.write_bytes(g)
# Return the value of the object resolved by our strong symbolic relocation.
struct.pack_into(">Q",g,24,0x204)
for i,w in enumerate((0x48000005,0x7c8802a6,0x3c840002,0xe884fcf8,0xe8640000,0x38000001,0x44000002)):
    struct.pack_into(">I",g,0x204+i*4,w)
reader=d/"reader";reader.write_bytes(g)
obj=bytearray(plain)
for off in (0x1d0+24,0xff20+15*24):
    name=struct.unpack_from(">I",obj,off)[0]
    struct.pack_into(">IBBHQQ",obj,off,name,0x11,0,8,0x1fe58,8)
ver=bytearray(plain)
pos=struct.unpack_from(">Q",ver,0xfe08)[0]+0x200
ver[pos:pos+4]=b"OLD\0"
ver[0x268:0x26e]=b"VER_1\0"
h=0
for ch in b"VER_1":
    h=(h<<4)+ch
    overflow=h&0xf0000000
    h=(h^(overflow>>24))&~overflow
struct.pack_into(">HHHHIII",ver,0x240,1,0,184,1,h,20,0)
struct.pack_into(">II",ver,0x254,0x68,0)
for i,(tag,val) in enumerate(((0x6ffffff0,0x1fe5c),(0x6ffffffc,0x240),(0x6ffffffd,1),(0,0))):
    struct.pack_into(">QQ",ver,0xfe00+(10+i)*16,tag,val)


def versions(b):
    ph=[struct.unpack_from(">IIQQQQQQ",b,struct.unpack_from(">Q",b,32)[0]+i*56)
        for i in range(struct.unpack_from(">H",b,56)[0])]
    dyn,=[p for p in ph if p[0]==2]
    tags={}
    for i in range(dyn[2],dyn[2]+dyn[5],16):
        tag,value=struct.unpack_from(">QQ",b,i)
        if not tag: break
        tags[tag]=value

    def mapped(va,size):
        p,=[p for p in ph if p[0]==1 and p[3]<=va and va+size<=p[3]+p[5]]
        return p[2]+va-p[3]

    def name(index):
        start=mapped(tags[5],tags[10])+index
        return b[start:b.index(b"\0",start)].decode("ascii")

    _,_,idx,count,_,aux,chain=struct.unpack_from(">HHHHIII",b,mapped(tags[0x6ffffffc],20))
    assert count==1 and chain==0 and tags[0x6ffffffd]==1
    ndx,=struct.unpack_from(">H",b,mapped(tags[0x6ffffff0],4)+2)
    nm,=struct.unpack_from(">I",b,mapped(tags[0x6ffffffc]+aux,4))
    sym,=struct.unpack_from(">I",b,mapped(tags[6],48)+24)
    return {"symbol":name(sym),"index":ndx,"definition_index":idx,"definition_name":name(nm)}


short=bytearray(obj)
# The declared table ends before dynsym[1], although an actual GNU bucket demands it.
short[0xff20+15*24:0xff20+16*24]=plain[0xff20+15*24:0xff20+16*24]
struct.pack_into(">Q",short,0x10130+3*64+32,24)
struct.pack_into(">QQ",short,0xfe10,21,0)
sparse_sysv=bytearray(short)
struct.pack_into(">QQ",sparse_sysv,0xfe10,4,0x190)
struct.pack_into(">QQ",sparse_sysv,0xfe20,21,0)
struct.pack_into(">I",sparse_sysv,0x194,1)

result={"case":{},"candidate":sha(a.candidate.read_bytes()),"upstream":sha(a.upstream.read_bytes())}
for key,given,app in (("object",obj,reader),("version",ver,main),("short-gnu",short,reader),("short-sysv",sparse_sysv,reader)):
    directory=d/key;directory.mkdir()
    src=directory/"libtest.so";src.write_bytes(given)
    source_status=run_loader(a.qemu,a.loader,directory,app)
    assert source_status==(42 if key=="version" else 184)
    entry={"source":sha(given),"consumer":sha(app.read_bytes()),"source_exit":source_status}
    if key=="version": entry["source_version"]=versions(given)
    for kind,binary in (("candidate",a.candidate),("upstream",a.upstream)):
        target=d/(key+"-"+kind);target.mkdir()
        out=target/"libtest.so";out.write_bytes(b"sentinel")
        call=subprocess.run([binary,"--add-rpath","x","--output",out,src],capture_output=True,timeout=10)
        b=out.read_bytes();assert src.read_bytes()==given
        if call.returncode:
            assert b==b"sentinel"
            if kind=="candidate": assert a.expect=="refusal" or (a.expect=="short-only" and not key.startswith("short-"))
            entry[kind]={"rc":call.returncode,"sentinel":True,"diagnostic":call.stderr.decode().strip()}
            continue
        status=run_loader(a.qemu,a.loader,target,app)
        row={"output":sha(b),"guest_exit":status}
        if key=="version": row["view"]=versions(b)
        if kind=="candidate":
            assert a.expect=="conflict" or (a.expect=="short-only" and key.startswith("short-"))
            assert status==(42 if key=="version" else 108)
            if key=="version": assert row["view"]["index"]==190 and row["view"]["definition_index"]==184
        entry[kind]=row
    result["case"][key]=entry
print(json.dumps(result,indent=2))
