"""Vary the location of an extra path in the source while keeping its target suffix and name alias."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
for key in ("source", "client", "editor", "upstream", "work"):
    parser.add_argument("--"+key, required=True, type=Path)
parser.add_argument("--watch", action="store_true", help="protect one byte at the later RPATH and enumerate fitting placements")
args = parser.parse_args()
work = args.work.resolve()
work.mkdir()
source = args.source.read_bytes()
base, stride, count = (struct.unpack_from(fmt, source, off)[0] for fmt,off in [("<Q",32),("<H",54),("<H",56)])
[ph] = [p for i in range(count) if (p:=struct.unpack_from("<II6Q", source, base+stride*i))[0] == 2]
offset, extent = ph[2], ph[5]
rows = []
for i in range(offset, offset+extent, 16):
    row = struct.unpack_from("<QQ", source, i)
    if row[0] == 0:
        break
    rows.append(row)
assert rows[0][0] == 29 and rows[1][0] == 14
assert 16*(len(rows)+2) <= extent
reports = {}
for name, position in [("both-leading",1),("after-soname",2),("last",len(rows))]:
    if args.watch and name != "after-soname":
        continue
    data = bytearray(source)
    seq = rows.copy()
    seq.insert(position,(15,rows[0][1]))
    for i,row in enumerate(seq):
        struct.pack_into("<QQ",data,offset+16*i,*row)
    assert struct.unpack_from("<Q",data,offset+16*len(seq))[0] == 0
    if args.watch:
        [h] = [base+i*stride for i in range(count) if struct.unpack_from("<I",data,base+i*stride)[0] == 0x6474e551]
        delta = 16*position
        struct.pack_into("<II6Q",data,h,0x6ffea000,4,ph[2]+delta,ph[3]+delta,ph[4]+delta,1,1,1)
    src = work / (name+".so")
    src.write_bytes(data)
    record = subprocess.check_output([sys.executable, Path(__file__).with_name("advance.py"), src,
                                      args.client, args.editor, args.upstream, work/name, *(["--grid"] if args.watch else [])],text=True)
    report = json.loads(record)
    if args.watch:
        print(json.dumps(report,indent=2))
        sys.exit(0)
    a = report["owners"]
    reports[name] = {key:report[key] for key in ("source","ordinary","upstream","owners")}
    reports[name]["table_byte_changes"] = [p-offset for p in a["changed_offsets"] if offset<=p<offset+extent]
print(json.dumps(reports,indent=2))
