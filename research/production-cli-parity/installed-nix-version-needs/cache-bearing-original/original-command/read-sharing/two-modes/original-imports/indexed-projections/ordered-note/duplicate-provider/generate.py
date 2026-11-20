"""Generate three version-reader controls from the pinned AArch64 ELF."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

source, destination = map(Path, sys.argv[1:])
original = source.read_bytes()
digest = hashlib.sha256(original).hexdigest()
expected = "a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88"
if digest != expected:
    raise SystemExit(f"expected source sha256 {expected}, got {digest}")
data = bytearray(original)


def read(fmt, offset):
    return struct.unpack_from("<" + fmt, data, offset)


def write(fmt, offset, *values):
    struct.pack_into("<" + fmt, data, offset, *values)


assert data[:6] == b"\x7fELF\x02\x01" and read("H", 18) == (183,)
phoff, shoff = read("QQ", 32)
phsize, phnum, shsize, shnum = read("HHHH", 54)
programs = [read("IIQQQQQQ", phoff + i * phsize) for i in range(phnum)]
sections = [read("IIQQQQIIQQ", shoff + i * shsize) for i in range(shnum)]
needs, = [s for s in sections if s[1] == 0x6ffffffe]
strings = sections[needs[6]]
pool = original[strings[4]:strings[4] + strings[5]]
name = b"libc.so.6\0"
pos = needs[4]
matches = []
for _ in range(needs[7]):
    index, _, following = read("III", pos + 4)
    if pool[index:index + len(name)] == name:
        matches.append((pos + 4, index))
    pos += following
(cell, old_index), = matches

# Put a second complete spelling just beyond the original pool in unused LOAD slack.
idx, = [i for i, p in enumerate(programs) if p[:2] == (1, 5) and p[5] == p[6]]
load = programs[idx]
start = (load[2] + load[5] + 7) // 8 * 8
addr = load[3] + start - load[2]
end = start + len(pool) + len(name)
assert end <= len(data) and not any(data[start:end])
assert all(s[1] == 8 or not s[5] or s[4] >= end or s[4] + s[5] <= start for s in sections)
assert all(i == idx or p[2] >= end or p[2] + p[5] <= start for i, p in enumerate(programs))
data[start:end] = pool + name
write("QQ", phoff + idx * phsize + 32, end - load[2], end - load[2])
write("QQQ", shoff + needs[6] * shsize + 16, addr, start, end - start)
dynamic, = [p for p in programs if p[0] == 2]
for pos in range(dynamic[2], dynamic[2] + dynamic[5], 16):
    tag, value = read("QQ", pos)
    if tag == 0:
        break
    if tag == 5:
        assert value == strings[3]
        write("Q", pos + 8, addr)
    if tag == 10:
        assert value == len(pool)
        write("Q", pos + 8, end - start)

baseline = bytes(data)
write("I", cell, len(pool))
duplicate = bytes(data)
changed = start + len(pool) + 3
data[changed] = ord("X")
variants = {}
for label, image in (("original", baseline), ("same", duplicate), ("different", bytes(data))):
    path = destination / label
    path.write_bytes(image)
    record = {"sha256": hashlib.sha256(image).hexdigest(), "length": len(image)}
    if label in ("original", "same"):
        path.chmod(0o700)
        subprocess.run([path.resolve()], check=True)
        record["nativeExit"] = 0
    variants[label] = record
print(json.dumps({
    "input": digest, "oldIndex": old_index, "newIndex": len(pool), "cell": cell,
    "mutatedNameByte": changed, "changedPositiveBytes": sum(x != y for x, y in zip(baseline, duplicate)),
    "negativeOnlyBytes": sum(x != y for x, y in zip(duplicate, data)), "cases": variants,
}, indent=2))
(destination / "args").write_text(f"{cell} {len(pool)} {changed}\n")
