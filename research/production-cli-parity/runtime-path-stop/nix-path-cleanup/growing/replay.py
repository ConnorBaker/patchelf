"""Generate the parent six sources first. Use the built 80713912 project and Cli in LEAN_PATH."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
for key in ("lean","sources","scanner","reference","work"):
    parser.add_argument(key,type=Path)
a=parser.parse_args()
a.work.mkdir(exist_ok=True)
assert not any(a.work.iterdir())
key=a.reference.name.split("-")[0].encode()
old=(str(a.reference)+"/path").encode()
wanted=(b"/new/"+b"b"*151)
def layout(data):
    base=struct.unpack_from("<Q",data,40)[0]
    stride,n=struct.unpack_from("<HH",data,58)
    sections=[struct.unpack_from("<IIQQQQIIQQ",data,base+stride*i) for i in range(n)]
    [sym]=[s for s in sections if s[1]==11]
    pool=sections[sym[6]]
    name=pool[4]+struct.unpack_from("<I",data,sym[4]+24)[0]
    return pool[4],pool[5],name,data[name:data.index(0,name)]

def check(file,src,export):
    subprocess.run([a.lean,"--run",here/"Grow.lean",src,file,"check"],check=True)
    q=json.loads(subprocess.check_output([sys.executable,here.parents[1]/"compound-rename/callable/lookup.py",file,export]))
    assert q[export]==42
    scan=subprocess.check_output([a.scanner,file,a.reference.name]).strip()
    return bool(scan)

report={}
for case in ("disjoint","suffix","last31","all32","whole","independent"):
    src=a.sources/(case+".so")
    dst=a.work/(case+".so")
    subprocess.run([a.lean,"--run",here/"Grow.lean",src,dst,"emit"],check=True)
    before=src.read_bytes()
    data=bytearray(dst.read_bytes())
    pool,size,name,export=layout(data)
    start,_,_,original=layout(before)
    assert original==export and pool!=start
    assert wanted+b"\0" in data[pool:pool+size]
    retained=check(dst,src,export.decode())
    word=data.find(key,pool,pool+size)
    row=dict(old_pool=start,new_pool=pool,registered=retained,key_offset=word,symbol_at=name)
    if case in ("suffix","last31"):
        assert word!=-1 and data[word-11:word-11+len(old)]==old and word<name
        data[word]=ord("X")
        witness=a.work/(case+"-witness.so")
        witness.write_bytes(data)
        row["witness_registered"]=check(witness,src,export.decode())
        assert not row["witness_registered"]
    assert retained==(case!="disjoint")
    report[case]=row
print(json.dumps(report,sort_keys=True,indent=2))
