"""Check the public unversioned rename against the real i386 glibc DSO handle."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

p = argparse.ArgumentParser()
for option in ("prefix","qemu","dlsym","parent-files","stale","baseline","routes","candidate","out"):
    p.add_argument("--"+option,type=Path,required=True)
args = p.parse_args()
out = args.out.resolve()
out.mkdir(exist_ok=False)
here = Path(__file__).resolve().parent
tools = args.prefix / "bin"
sysroot = args.prefix / "i686-linux-gnu"
lib = sysroot / "lib"
env = dict(os.environ, LD_LIBRARY_PATH=str(args.prefix / "lib/aarch64-linux-gnu"))
def build(tool, *cmd):
    subprocess.run([tools / ("i686-linux-gnu-"+tool), *cmd],cwd=out,env=env,check=True)
for name in ("old.so","V2"):
    shutil.copyfile(args.parent_files/name,out/name)
shutil.copyfile(out/"old.so",out/"old")
build("as","--32",here/"plain.s","-o","plain.o")
build("ld","-shared","--hash-style=sysv","-soname","new.so","--no-as-needed","-o","base.so","plain.o","-L.","-l:old.so")
build("gcc","-B"+str(tools)+"/","-fno-pie","-fno-stack-protector","-c",here/"data.c","-o","data.o")
build("ld","-o","data","-dynamic-linker","/lib/ld-linux.so.2",lib/"crt1.o",lib/"crti.o","data.o",lib/"libc.so.6",lib/"libc_nonshared.a",lib/"ld-linux.so.2",lib/"crtn.o")
def file(n):
    return out/(n+".so")
subprocess.run([sys.executable,here/"plain.py",file("base"),file("ordered")],check=True)
shutil.copyfile(args.stale,file("stale"))
def u32(b,p):
    return struct.unpack_from("<I",b,p)[0]
def put(b,p,v):
    struct.pack_into("<I",b,p,v)
def separate(b):
    old=u32(b,0x2fac)
    b[0x900:0x900+180]=b[old:old+180]
    put(b,0x2fac,0x900)
    for p in (52+16,52+20):
        put(b,p,0xa00)
b=bytearray(file("ordered").read_bytes())
put(b,0x300+14*16,17)
file("live-name").write_bytes(b)
separate(b)
file("live-name-stored").write_bytes(b)
b=bytearray(file("ordered").read_bytes())
p=0x300+40*16
struct.pack_into("<III",b,p,8,0x158+17,3)
b[p+12]=0x11
struct.pack_into("<H",b,p+14,3)
file("object").write_bytes(b)
separate(b)
put(b,p+4,0x2f9c)
file("index-object").write_bytes(b)
def guest(driver,path,name):
    result=subprocess.run([args.qemu,"-L",sysroot,"-E","LD_LIBRARY_PATH="+str(out),
                           driver,path,name],capture_output=True,timeout=8)
    return [result.returncode,result.stdout.hex()]
rows=[]
cases=[("ordered","V2"),("stale","V2"),("live-name","V2"),("live-name-stored","V2"),
       ("object","V2"),("object","old"),("index-object","V2")]
for name,wanted in cases:
    source=file(name)
    extra= "old.so" if name.startswith("live-name") else ("other" if name in ("object","index-object") else None)
    def observe(path):
        answer=guest(args.dlsym,path,"answer")
        other=guest(out/"data" if extra=="other" else args.dlsym,path,extra) if extra else None
        return [answer,other]
    initial=observe(source)
    assert initial[0]==[35,""]
    for label,binary in [("original",args.baseline),("routes",args.routes),("optional",args.candidate)]:
        output=file(f"{name}-{wanted}-{label}")
        output.write_bytes(b"sentinel")
        edited=subprocess.run([binary,"--replace-needed","old.so",wanted,"--output",output,source],capture_output=True,timeout=10)
        row=dict(case=name,request=wanted,edit=label,source=digest(source),initial=initial,rc=edited.returncode,
                 diagnostic=edited.stderr.decode().strip(),output=digest(output))
        if edited.returncode:
            assert output.read_bytes()==b"sentinel",row
        else:
            row["observed"]=observe(output)
            needed=subprocess.check_output([binary,"--print-needed",output]).decode().splitlines()
            assert needed==[wanted],row
        if label=="optional":
            if name=="live-name" or (name=="object" and wanted=="V2"):
                assert edited.returncode!=0,row
            else:
                assert row.get("observed")==initial,row
        if label=="original" and name=="ordered":assert row.get("observed")[0]==[88,""],row
        if label=="original" and name=="index-object":assert row.get("observed")[1]!=initial[1],row
        rows.append(row)
receipt=dict(binaries={k:digest(v) for k,v in [("original",args.baseline),("routes",args.routes),("optional",args.candidate)]},cases=rows)
(out/"results.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(len(rows),"public edits")
