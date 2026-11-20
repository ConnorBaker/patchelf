"""Use a GNU separate-debug AArch64 shared library and the a7751b47 Lean imports."""
from argparse import ArgumentParser
from pathlib import Path
import json
import struct
import subprocess

parser = ArgumentParser()
for name in ("debug", "lean", "out"):
    parser.add_argument("--" + name, type=Path, required=True)
args = parser.parse_args()
src = args.debug.read_bytes()
off, = struct.unpack_from("<Q", src, 32)
step, count = struct.unpack_from("<HH", src, 54)
rows = [(off+i*step, struct.unpack_from("<IIQQQQQQ", src, off+i*step)) for i in range(count)]
_, dyn = next(row for row in rows if row[1][0] == 2)
pos, load = next(row for row in rows if row[1][0] == 1 and row[1][3] <= dyn[3] < row[1][3]+row[1][6])
delta = dyn[3] - load[3]
assert dyn[5] == load[5] == 0 and delta+16 <= load[6] and load[2] > len(src)
args.out.mkdir(parents=True, exist_ok=False)
names = []
for k, byte in [(0,0), (1,0), (1,29), (7,0), (8,0), (8,29)]:
    data = bytearray(src)
    if k:
        size = delta+k
        struct.pack_into("<Q", data, pos+32, size)
        data.extend(bytes(load[2]+size-len(data)))
        data[load[2]+delta] = byte
    p = args.out / f"backed-{k}-tag-{byte}.debug"
    p.write_bytes(data)
    names.append(p)
cmd = [args.lean, "--run", Path(__file__).with_name("Read.lean"), *names]
lines = subprocess.check_output(cmd, text=True).splitlines()
assert len(names) == len(lines)
print(json.dumps(dict(zip((p.name for p in names), lines)), indent=2))
