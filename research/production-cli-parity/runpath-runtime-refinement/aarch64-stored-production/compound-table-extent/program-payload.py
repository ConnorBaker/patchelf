"""Elect a program payload that intersects one field of the growing DYNAMIC declaration."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for key in ("middle","editor","loader","out"):
    parser.add_argument("--"+key, type=Path, required=True)
args = parser.parse_args()
args.out.mkdir()
original = args.middle.read_bytes()
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(original) == json.loads(Path(__file__).with_name("results.json").read_text())["intermediate"]
tag = 0x600000e1

def programs(data):
    phoff = struct.unpack_from("<Q",data,32)[0]
    stride,count = struct.unpack_from("<HH",data,54)
    return [(phoff+i*stride, struct.unpack_from("<IIQQQQQQ",data,phoff+i*stride)) for i in range(count)]

def observe(data):
    record, = [p for _,p in programs(data) if p[0] == tag]
    assert record[5] == 8
    return struct.unpack_from("<Q",data,record[2])[0]

phdrs = programs(original)
dynamic, = [off for off,p in phdrs if p[0] == 2]
stack, = [off for off,p in phdrs if p[0] == 0x6474e551 and p[5] == 0]
results = {}
for label,offset in (("address",dynamic+16),("size",dynamic+32)):
    data = bytearray(original)
    load, = [p for _,p in phdrs if p[0] == 1 and p[2] <= offset and offset+8 <= p[2]+p[5]]
    address = load[3] + offset - load[2]
    struct.pack_into("<IIQQQQQQ",data,stack,tag,4,offset,address,address,8,8,8)
    source,dest = args.out/(label+".source"),args.out/(label+".edited")
    source.write_bytes(data)
    dest.write_bytes(b"sentinel")
    row = {"source":sha(data),"before":observe(data),
           "nativeBefore":subprocess.check_output([args.loader,source,"--version"],text=True).strip()}
    cmd = subprocess.run([args.editor,"--set-rpath","libc.so.6","--output",dest,source],capture_output=True)
    row.update(status=cmd.returncode,error=cmd.stderr.decode().strip(),destination=sha(dest.read_bytes()))
    if cmd.returncode == 0:
        row["after"] = observe(dest.read_bytes())
        row["nativeAfter"] = subprocess.check_output([args.loader,dest,"--version"],text=True).strip()
    else:
        assert dest.read_bytes() == b"sentinel"
    assert source.read_bytes() == data
    results[label] = row
print(json.dumps({"editor":sha(args.editor.read_bytes()),"middle":sha(original),"cases":results},indent=2))
