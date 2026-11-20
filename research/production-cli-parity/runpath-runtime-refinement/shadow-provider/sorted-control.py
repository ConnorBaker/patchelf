"""Run in a generated provider fixture directory containing a/, b/, and shadow."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("fixture", type=Path)
parser.add_argument("qemu", type=Path)
parser.add_argument("sysroot", type=Path)
parser.add_argument("editors", type=Path, nargs="+")
args = parser.parse_args()
data = bytearray((args.fixture / "shadow").read_bytes())
phoff, = struct.unpack_from("<I", data, 28)
width, count = struct.unpack_from("<HH", data, 42)
assert width == 32
slots = list(range(phoff, phoff + width * count, width))
rows = [struct.unpack_from("<8I", data, s) for s in slots]
load_slots = [s for s, r in zip(slots, rows) if r[0] == 1]
loads = sorted((r for r in rows if r[0] == 1), key=lambda r: r[2])
assert all(s < load_slots[0] for s, r in zip(slots, rows) if r[0] in (3, 6))
assert all(a[2] + a[5] <= b[2] for a, b in zip(loads, loads[1:]))
for s, row in zip(load_slots, loads):
    assert row[4] <= row[5] and row[1] % 4096 == row[2] % 4096
    assert row[7] == 4096
    struct.pack_into("<8I", data, s, *row)
source = args.fixture / "sorted-shadow"
source.write_bytes(data)
source.chmod(0o755)
env = {k: v for k, v in os.environ.items() if not k.startswith(("LD_", "QEMU_"))}

def guest(path):
    return subprocess.run([args.qemu, "-L", args.sysroot, path], env=env).returncode

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

record = dict(source=digest(source), guest=guest(source), load_rows=loads, cases=[])
for index, editor in enumerate(args.editors):
    output = args.fixture / f"sorted-edit-{index}"
    shutil.copy2(source, output)
    edit = subprocess.run([editor, "--set-rpath", "$ORIGIN/b", output], capture_output=True)
    query = subprocess.run([editor, "--print-rpath", output], capture_output=True)
    record["cases"].append(dict(editor=digest(editor), output=digest(output), status=edit.returncode,
                                query_status=query.returncode, path=query.stdout.decode().strip(),
                                guest=guest(output)))
print(json.dumps(record, indent=2))
