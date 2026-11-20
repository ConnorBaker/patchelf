"""Compare one file-backed 64 KiB writable LOAD prefix in the registered ELF pair."""
import hashlib
import json
from pathlib import Path
import struct
import sys

source, replacement, control = map(Path, sys.argv[1:])
before, after = source.read_bytes(), replacement.read_bytes()
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(before) == "0741fb7c6bc851ae4557728930c36ff7ebd15aabd42332fbffd5241baf9fb45b"
assert sha(after) == "bc099ab162cd64bd8c2aa8bffd2db0ed5f61d94fba6b1a6fe187a25f4a2ddff8"
old = b"/old"
assert before.count(old) == 1 and old not in after
page = 65536


def prefix(b):
    ph = struct.unpack_from("<Q", b, 32)[0]
    size, count = struct.unpack_from("<2H", b, 54)
    rows = [struct.unpack_from("<II6Q", b, ph + i * size) for i in range(count)]
    row, = [r for r in rows if r[0] == 1 and r[1] == 6]
    file_page = row[2] // page * page
    va_page = row[3] // page * page
    assert row[2] - file_page == row[3] - va_page
    return file_page, va_page, row[3]


f, v, stop = prefix(before)
where = v + before.index(old) - f
g, u, end = prefix(after)
assert v <= where and u <= where and where + len(old) <= min(stop, end)
i = g + where - u
assert after[i:i + len(old)] == bytes(len(old))
changed = bytearray(after)
changed[i:i + len(old)] = old
assert changed.count(old) == 1
with control.open("xb") as stream:
    stream.write(changed)
control.chmod(0o755)
print(json.dumps({"page": page, "address": where, "old_file_offset": before.index(old),
    "new_file_offset": i, "before": old.hex(), "after": after[i:i+len(old)].hex(),
    "source": sha(before), "clean": sha(after), "restored_four_bytes": sha(changed),
    "occurrences": [before.count(old), after.count(old), changed.count(old)]}, indent=2))
