import hashlib
import json
import os
import struct
import subprocess
import sys
from pathlib import Path

tool, source, stage = map(Path, sys.argv[1:])
stage.mkdir(exist_ok=True)
original = source.read_bytes()
def sha(b):
    return hashlib.sha256(b).hexdigest()
def run(*args):
    return subprocess.run([os.fsencode(x) for x in args], capture_output=True)

base = struct.unpack_from("<Q", original, 32)[0]
stride, count = struct.unpack_from("<HH", original, 54)
entry = struct.unpack_from("<Q", original, 24)[0]
nulls = [base + i * stride for i in range(count) if struct.unpack_from("<I", original, base + i*stride)[0] == 0]
assert len(nulls) == 1
at = nulls[0]
report = {}
for name, point in (("alias", None), ("text", entry)):
    data = bytearray(original)
    struct.pack_into("<I", data, at, 0x60001234)
    if point is not None:
        struct.pack_into("<QQQQQQ", data, at + 8, point, point, point, 4, 4, 4)
    inp, out = stage/name, stage/(name+".out")
    inp.write_bytes(data)
    inp.chmod(0o755)
    out.write_bytes(b"untouched")
    proc = run(tool, "--set-rpath", b"\xff", "--output", out, inp)
    if proc.returncode == 0:
        out.chmod(0o755)
    report[name] = {"input":sha(data), "program_row":list(struct.unpack_from("<IIQQQQQQ",data,at)),
                    "source_guest":run(inp).returncode,"setter":proc.returncode,
                    "diagnostic":proc.stderr.decode(),"destination":sha(out.read_bytes()),
                    "sentinel":out.read_bytes()==b"untouched","guest":run(out).returncode if proc.returncode==0 else None}
print(json.dumps(report,indent=2))
