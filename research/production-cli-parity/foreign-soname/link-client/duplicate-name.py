"""Compare ordered SONAME entries with the name read by each executable consumer."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for key in ("library", "editor", "upstream", "loader", "guest", "qemu", "work"):
    parser.add_argument("--" + key, type=Path, required=True)
args = parser.parse_args()
source = args.library.read_bytes()
assert hashlib.sha256(source).hexdigest() == "3be252240c726af7af9a54e385e660c6302e0d31610231340fa0da118efa252b"
args.work.mkdir()
phoff = struct.unpack_from("<I", source, 28)[0]
stride, count = struct.unpack_from("<HH", source, 42)
programs = [struct.unpack_from("<8I", source, phoff + i * stride) for i in range(count)]
dynamic, = [p for p in programs if p[0] == 2]
rows = []
for offset in range(dynamic[1], dynamic[1] + dynamic[4], 8):
    tag, index = struct.unpack_from("<II", source, offset)
    if tag == 0:
        break
    rows.append((offset, tag, index))
stop = rows[-1][0] + 8
assert stop + 16 <= dynamic[1] + dynamic[4] and source[stop:stop+16] == bytes(16)
earlier, = [i for i, tag, value in rows if tag == 14]
address, = [v for i, tag, v in rows if tag == 5]
size, = [v for i, tag, v in rows if tag == 10]
pool, = [p[1] + address - p[2] for p in programs if p[0] == 1 and p[2] <= address and address + size <= p[2] + p[4]]
last_name = b"ZLIB_1.2.0"
index = source.index(last_name + bytes(1), pool, pool+size) - pool

def invoke(argv):
    r = subprocess.run(argv, capture_output=True, timeout=15)
    return [r.returncode, r.stdout.decode().strip(), r.stderr.decode().strip()]

def lookup(file, name):
    return invoke([args.qemu, args.loader, "--library-path", args.loader.parent, args.guest, file.resolve(), name])

results = {}
for label in ("two-readable", "earlier-outside-pool"):
    data = bytearray(source)
    struct.pack_into("<II", data, stop, 14, index)
    if label == "earlier-outside-pool":
        struct.pack_into("<I", data, earlier+4, size)
    original = args.work / label
    original.write_bytes(data)
    row = {"source": hashlib.sha256(data).hexdigest(), "original_lookup": lookup(original, last_name)}
    for tool, editor in (("candidate", args.editor), ("upstream", args.upstream)):
        dst = args.work / (label + "-" + tool)
        dst.write_bytes(b"sentinel")
        printed = invoke([editor, "--print-soname", original])
        edited = invoke([editor, "--set-soname", "zlibVersion", "--output", dst, original])
        record = {"print": printed, "set": edited}
        if edited[0] == 0:
            record["lookup"] = lookup(dst, "zlibVersion")
        else:
            assert dst.read_bytes() == b"sentinel"
        row[tool] = record
    assert original.read_bytes() == data
    results[label] = row
print(json.dumps({"sha256": {key: hashlib.sha256(getattr(args,key).read_bytes()).hexdigest()
                             for key in ("library","editor","upstream","loader","guest","qemu")},
                  "dynamic_offsets": [earlier,stop], "pool_size": size, "results": results}, indent=2))
