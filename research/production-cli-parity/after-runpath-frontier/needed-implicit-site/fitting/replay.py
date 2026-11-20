"""Use prebuilt linked i386 fixtures and a genuine guest loader to distinguish two dependency users."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess

p = argparse.ArgumentParser()
for name in ("needed", "mapped", "distinct", "before", "after", "qemu", "sysroot", "out"):
    p.add_argument("--" + name, type=lambda s: Path(s).resolve(), required=True)
a = p.parse_args()
a.out.mkdir()
(a.out / "xx").mkdir()
for name in ("aaa", "bbb"):
    (a.out / "xx" / name).symlink_to(a.needed / "provider.so")
(a.out / "a").mkdir()
for name, provider in [("libchoice.so", "a"), ("other.so", "b")]:
    shutil.copy(a.mapped / provider / "libchoice.so", a.out / "a" / name)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(path):
    return subprocess.run([a.qemu, "-L", a.sysroot, path], cwd=a.out).returncode

def source_index_observer(source):
    data = bytearray(source.read_bytes())
    word = lambda o: struct.unpack_from("<I", data, o)[0]
    headers = [struct.unpack_from("<8I", data, word(28) + 32 * i)
               for i in range(struct.unpack_from("<H", data, 44)[0])]
    def file(va):
        return next(h[1] + va - h[2] for h in headers if h[0] == 1 and h[2] <= va < h[2] + h[4])
    dyn, = (h for h in headers if h[0] == 2)
    rows = {}
    for row in range(dyn[1], dyn[1] + dyn[4], 8):
        if word(row) == 0:
            break
        rows[word(row)] = (row, word(row + 4))
    needed_cell = dyn[2] + rows[1][0] + 4 - dyn[1]
    rel = file(rows[17][1])
    assert word(rel + 4) == 8
    struct.pack_into("<I", data, rel, needed_cell)
    entry = word(24)
    start = file(entry)
    assert data[start:start+8] == bytes.fromhex("e8000000005b81eb") and word(start+8) == entry+5
    # The linked startup computes load bias in EBX. Read the relocated word,
    # subtract this bias and exit with the original in-memory index.
    code = bytes.fromhex("8b83") + struct.pack("<I", needed_cell) + bytes.fromhex("29d889c3b801000000cd80")
    data[start+12:start+12+len(code)] = code
    return data

s = a.out / "index"
s.write_bytes(source_index_observer(a.needed / "spare-alias.source"))
s.chmod(0o755)
# Start with the independently generated distinct DYNAMIC/pool fixture.
# The requested dependency occurs at index 31 only in the linked table and
# index 42 only in the runtime table. Its original dependency is unchanged.
data = bytearray(a.distinct.read_bytes())
for pos in (0x101f, 0x502a):
    assert data[pos:pos+10] == b"$ORIGIN/b\0"
    data[pos:pos+10] = b"other.so\0\0"
multi = a.out / "multi"
multi.write_bytes(data)
multi.chmod(0o755)
records = []
for name, source, old, new, native, previous, fixed in [
    ("different-indices", multi, "libchoice.so", "other.so", 35, 35, 88),
    ("index", s, "xx/aaa", "xx/bbb", 9, 2, 9),
    ("nominal", a.mapped / "source", "libchoice.so", "other.so", 35, 88, 88),
    ("shadow", a.mapped / "shadow", "libchoice.so", "other.so", 35, 35, 88),
]:
    local = a.out / (name + ".source")
    shutil.copy(source, local)
    start = digest(local)
    assert run(local) == native
    for tag, cli, wanted in [("before", a.before, previous), ("after", a.after, fixed)]:
        target = a.out / (name + "." + tag)
        proc = subprocess.run([cli, "--replace-needed", old, new, "--output", target, local],
                              cwd=a.out, capture_output=True)
        assert proc.returncode == 0, (name, proc.stderr)
        assert subprocess.check_output([cli, "--print-needed", target]) == (new + "\n").encode()
        cells = []
        if name == "different-indices":
            raw = target.read_bytes()
            cells = [struct.unpack_from("<I", raw, off)[0] for off in (0x3f58, 0x6f58)]
            if tag == "after":
                assert cells == [31, 42], cells
        end = run(target)
        assert end == wanted and digest(local) == start, (name, tag, end)
        records.append(dict(case=name, version=tag, executable=digest(cli), source=start,
                            output=digest(target), requested=new, sourceGuest=native, guest=end, electedIndices=cells))
print(json.dumps(records, indent=2))
