"""Compare the actual original and shared CLI postcondition on one independently varied emitted file."""
import argparse, hashlib, json, os, struct, subprocess
from pathlib import Path

p = argparse.ArgumentParser()
for arg in ["base","shared","source","output","work","lake"]:
    p.add_argument("--" + arg,type=Path,required=True)
a = p.parse_args()
a.work.mkdir()
source, output = a.source.read_bytes(), a.output.read_bytes()
# The equal-gap writer selected VA 0x8600. This runtime address is backed at file 0x5600.
assert struct.unpack_from("<I", output, 0x6fc8)[0] == 0x8600
offsets = {"unchanged":None, "padding":0x5610, "hash":0x5614, "flags":0x5618, "other":0x561a,
           "mapped-needed":0x6f58, "mapped-provider":0x5604}
files = []
for name,offset in offsets.items():
    data = bytearray(output)
    if offset is not None: data[offset] ^= 1
    f = a.work / name
    f.write_bytes(data)
    files.append(f)
def run(root):
    proc = subprocess.run([a.lake,"env","lean","--run",Path(__file__).with_name("CompareRead.lean"),a.source,*files],
                          cwd=root, text=True, capture_output=True, check=True)
    return proc.stdout.splitlines()
old, new = run(a.base), run(a.shared)
accepted = lambda line: line == "Except.ok ()"
expected = [name in ("unchanged","padding") for name in offsets]
assert list(map(accepted,old)) == list(map(accepted,new)) == expected, (old,new)
digest = lambda data: hashlib.sha256(data).hexdigest()
print(json.dumps({"source":digest(source), "output":digest(output),"cases":[
    {"label":name,"offset":offset,"digest":digest(f.read_bytes()),"original":x,"shared":y}
    for (name,offset),f,x,y in zip(offsets.items(), files, old, new)]},indent=2))
