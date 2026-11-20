"""Check separately backed RUNPATH rows where the desired indices must differ."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for key in ("aa", "destination", "qemu", "sysroot", "editor"):
    parser.add_argument(key, type=Path)
args = parser.parse_args()
work = args.destination
work.mkdir(exist_ok=False)
for name in ("a","b"):
    shutil.copytree(args.aa.parent/name, work/name)
env={k:v for k,v in os.environ.items() if not k.startswith(("LD_","QEMU_"))}
origins=runpy.run_path(str(Path(__file__).with_name("read-origins.py")))["origins"]
width=0x6f54
src=bytearray(args.aa.read_bytes())
while struct.unpack_from("<I",src,width)[0]!=10:
    assert width < 0x6ff4 and struct.unpack_from("<I",src,width)[0]!=0
    width+=8
assert struct.unpack_from("<I",src,width+4)[0]==41
struct.pack_into("<I",src,width+4,52)
assert src[0x501f:0x5029]==b"$ORIGIN/b\x00"
src[0x501f:0x5029]=b"XXXXXXXXX\x00"
src[0x502a:0x5034]=b"$ORIGIN/b\x00"

def view(path):
    data=path.read_bytes()
    sym=subprocess.check_output(["readelf","-sW",path],text=True)
    symbol,=[line.split()[-1] for line in sym.splitlines() if line.strip().startswith("7:")]
    print_path=subprocess.run([args.editor,"--print-rpath",path],capture_output=True,check=True).stdout.decode().strip()
    return dict(sha256=hashlib.sha256(data).hexdigest(), reads=origins(path), symbol=symbol, public=print_path,
                guest=subprocess.run([args.qemu,"-L",args.sysroot,path],env=env,capture_output=True).returncode)
def emit(name, data):
    p=work/name
    p.write_bytes(data)
    p.chmod(0o755)
    return p

source=emit("source",src)
requested=b"$ORIGIN/b\0"
def indices(pool):
    return [i for i in range(len(pool)) if pool.startswith(requested,i)]
nominal=indices(src[0x1000:0x1000+41])
mapped=indices(src[0x5000:0x5000+52])
assert nominal==[31] and mapped==[42]
cases={}
for label,left,right in (("same31",31,31),("same42",42,42),("distinct",31,42)):
    target=bytearray(src)
    struct.pack_into("<I",target,0x3f60,left)
    struct.pack_into("<I",target,0x6f60,right)
    p=emit(label,target)
    if label=="same42":
        # Section index 42 is outside its declared pool. The command can reject it.
        proc=subprocess.run([args.editor,"--print-rpath",p],capture_output=True)
        cases[label]=dict(query_exit=proc.returncode, stdout=proc.stdout.decode().strip(),
                          guest=subprocess.run([args.qemu,"-L",args.sysroot,p],env=env,capture_output=True).returncode)
    else:
        cases[label]=view(p)
edited=emit("edited",src)
edit=subprocess.run([args.editor,"--set-rpath","$ORIGIN/b",edited],capture_output=True)
cases["command"]=dict(status=edit.returncode,stderr=edit.stderr.decode().strip(),output=view(edited))
print(json.dumps(dict(editor=hashlib.sha256(args.editor.read_bytes()).hexdigest(),
                      nominal=nominal, mapped=mapped, source=view(source), cases=cases),indent=2))
