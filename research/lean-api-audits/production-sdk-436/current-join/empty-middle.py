"""Vary only the middle DSO's path tag under an ancestor with a fixed RPATH."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess

p=argparse.ArgumentParser(description=__doc__)
for name in ("main_rpath", "providers", "out", "qemu", "sysroot"):
    p.add_argument(name,type=Path)
p.add_argument("editors",type=Path,nargs="+")
args=p.parse_args()
env={"PATH":"/usr/bin:/bin","LANG":"C"}
work=args.out.resolve()
work.mkdir(exist_ok=False)
for name in ("a","override"):
    (work/name).mkdir()
    for f in (args.providers/name).glob("*.so"):
        shutil.copy2(f,work/name/f.name)
main=work/"main"
shutil.copy2(args.main_rpath,main)
lib=work/"a/libchoice.so"
raw=lib.read_bytes()
sha=lambda data:hashlib.sha256(data).hexdigest()
def path_tag(data):
    phoff,=struct.unpack_from("<I",data,28)
    size,count=struct.unpack_from("<HH",data,42)
    dyn,=[row for row in struct.iter_unpack("<8I",data[phoff:phoff+size*count]) if row[0]==2]
    rows=[]
    for at in range(dyn[1],dyn[1]+dyn[4],8):
        tag,val=struct.unpack_from("<II",data,at)
        if tag==0:
            return rows,at
        if tag in (15,29):
            rows.append([tag,val])
    raise ValueError("missing DT_NULL")
def world():
    return [subprocess.run([args.qemu,"-L",args.sysroot,*extra,main],cwd="/",env=env,
             capture_output=True,timeout=30).returncode for extra in
            ([],["-E","LD_LIBRARY_PATH="+str(work/"override")])]
rows,stop=path_tag(raw)
assert rows==[] and raw[stop:stop+16]==bytes(16)
record={}
for tag in (0,15,29):
    data=bytearray(raw)
    struct.pack_into("<II",data,stop,tag,0)
    lib.write_bytes(data)
    case=dict(source=sha(data), tags=path_tag(data)[0], worlds=world(), commands=[])
    for editor in args.editors:
        for operation in (["--remove-rpath"],["--set-rpath",""]):
            lib.write_bytes(data)
            proc=subprocess.run([editor,*operation,lib],env=env,capture_output=True,timeout=30)
            new=lib.read_bytes()
            case["commands"].append(dict(editor=sha(editor.read_bytes()), argv=operation,
                status=proc.returncode,error=proc.stderr.decode().strip(),target=sha(new),
                tags=path_tag(new)[0],worlds=world()))
    record[tag]=case
print(json.dumps(dict(main=sha(main.read_bytes()), first_null_offset=stop, cases=record),indent=2))
