"""Compare equal and conflicting uses of the physical bytes of PT_DYNAMIC."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for flag in ("source","lean","out"):
    parser.add_argument("--"+flag, type=Path, required=True)
args = parser.parse_args()
root = args.out.resolve()
root.mkdir(parents=True, exist_ok=False)
source = args.source.read_bytes()
digest = lambda data: hashlib.sha256(data).hexdigest()
def read(fmt,data,pos):
    return struct.unpack_from("<"+fmt,data,pos)

ph, = read("Q",source,32)
width,count = read("HH",source,54)
dyn, = [row for i in range(count)
        if (row:=read("IIQQQQQQ",source,ph+i*width))[0]==2]
offset,address,size = dyn[2],dyn[3],dyn[5]
rows = [read("QQ",source,i) for i in range(offset,offset+size,16)]
end = next(i for i,row in enumerate(rows) if row[0]==0)*16
cases = {"before":0, "ends-at-stop":end-24, "crosses-stop":end-8}
report = {"binary":digest(args.lean.read_bytes()),"input":digest(source),"cases":{}}
for name,index in cases.items():
    data = bytearray(source)
    for i,(tag,_) in enumerate(rows):
        if tag in (23,2):
            struct.pack_into("<Q",data,offset+i*16+8,address+index if tag==23 else 24)
    inp = root/(name+".in")
    out = root/(name+".out")
    inp.write_bytes(data)
    command = subprocess.run([args.lean.resolve(),"--set-rpath","$ORIGIN/lib",
                              "--output",out,inp],capture_output=True)
    rec = {"source":digest(data),"address":address+index,"exit":command.returncode,
           "stderr":command.stderr.decode(),"output":digest(out.read_bytes()) if out.exists() else None}
    assert digest(inp.read_bytes())==rec["source"]
    if name=="crosses-stop":
        assert rec["exit"]!=0 and rec["output"] is None and "changes runtime relocations" in rec["stderr"]
    else:
        assert rec["exit"]==0 and rec["output"]
    report["cases"][name] = rec
(root/"overlaps.json").write_text(json.dumps(report,indent=2)+"\n")
