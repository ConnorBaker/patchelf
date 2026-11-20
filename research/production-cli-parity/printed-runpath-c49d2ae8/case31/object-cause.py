"""Isolate the ordinary setter refusal on the original GNU gold property input."""
from argparse import ArgumentParser
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess

parser = ArgumentParser(description=__doc__)
for arg in ("older","current","dest"):
    parser.add_argument(arg,type=Path)
parser.add_argument("--lean",type=Path,help="Lean with c49d2ae8 modules on LEAN_PATH")
a = parser.parse_args()
a.dest.mkdir(exist_ok=False)
here = Path(__file__).resolve().parent
source = gzip.decompress((here/"app.gz").read_bytes())
arg = json.loads((here/"observed.json").read_text())["operand"]
(a.dest/"renamed.so.0").write_bytes(gzip.decompress((here/"libdep.so.0.gz").read_bytes()))

def objects(buf):
    off, = struct.unpack_from("<Q",buf,40)
    step,n = struct.unpack_from("<HH",buf,58)
    sections = [struct.unpack_from("<II4QII2Q",buf,off+i*step) for i in range(n)]
    sym, = [r for r in sections if r[1]==2]
    names = sections[sym[6]][4]
    found = {}
    for at in range(sym[4],sym[4]+sym[5],24):
        name,info,_,index,addr,length = struct.unpack_from("<IBBHQQ",buf,at)
        if info%16 != 1 or not length or index >= n:
            continue
        owner = sections[index]
        pos = owner[4]+addr-owner[3]
        key = buf[names+name:].split(b"\0",1)[0].decode()
        found[key] = (at+4,names+name,buf[pos:pos+length] if owner[1]!=8 else b"")
    return found

observed = objects(source)
report = {"len_operand":len(arg.encode()),"sources":{}}
for label in ("original","rename_only","got_notype","dynamic_notype","size-200","size-201","size-464","size-465"):
    buf = bytearray(source)
    if label=="rename_only":
        buf[observed["_DYNAMIC"][1]] = ord("X")
    if label.endswith("_notype"):
        name = "_DYNAMIC" if label=="dynamic_notype" else "_GLOBAL_OFFSET_TABLE_"
        buf[observed[name][0]] &= 0xf0
    if label.startswith("size-"):
        struct.pack_into("<Q",buf,observed["_DYNAMIC"][0]+12,int(label[5:]))
    src = a.dest/(label+".elf")
    src.write_bytes(buf)
    record = {"input":sha256(buf).hexdigest()}
    if a.lean:
        stage = subprocess.check_output([a.lean,"--run",here/"Stage.lean",src],text=True)
        record["initialObjects"] = stage.rstrip().split(": ",1)[1]
    for mode,editor in (("previous",a.older),("current",a.current)):
        out = a.dest/(label+"-"+mode)
        p = subprocess.run([editor,"--set-rpath",arg,"--output",out,src],capture_output=True)
        result = {"status":p.returncode,"stderr":p.stderr.decode()}
        if p.returncode == 0:
            native = subprocess.run([out.resolve()],env={**os.environ,"LD_LIBRARY_PATH":str(a.dest.resolve())},capture_output=True)
            printed = subprocess.check_output([editor,"--print-rpath",out],text=True).rstrip("\n")
            assert native.returncode==0 and native.stdout==b"42" and printed==arg
            result.update(native=42,exact_path=True,output=sha256(out.read_bytes()).hexdigest())
            if label=="original":
                after = objects(out.read_bytes())
                delta = {}
                for name,(_,_,old) in observed.items():
                    new = after[name][2]
                    assert len(old)==len(new)
                    delta[name] = [i for i,(x,y) in enumerate(zip(old,new)) if x!=y]
                result["changed_bytes_by_object"] = delta
                old,new = observed["_DYNAMIC"][2],after["_DYNAMIC"][2]
                result["dynamic_rows"] = [[slot,*struct.unpack_from("<QQ",old,slot),*struct.unpack_from("<QQ",new,slot)] for slot in range(0,len(old),16) if old[slot:slot+16]!=new[slot:slot+16]]
        record[mode]=result
    report["sources"][label]=record
print(json.dumps(report,indent=2))
