"""Round-trip two distinct undecodable POSIX names through the ordinary flag parser and guest."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess

parser = argparse.ArgumentParser()
for name in ["editor", "versions", "work", "qemu", "sysroot"]:
    parser.add_argument("--" + name, type=Path, required=True)
a = parser.parse_args()
a.work.mkdir(exist_ok=False)
lib = a.work / "a"
lib.mkdir()
first, second, replacement = b"lib\xff.so", b"lib\xfe.so", b"lib\xef\xbf\xbd.so"
for name, provider in [(first, "libchoice.so"), (second, "other.so")]:
    shutil.copy2(a.versions / "a" / provider, lib / os.fsdecode(name))
def run_guest(path):
    return subprocess.run([a.qemu, "-L", a.sysroot, path], capture_output=True).returncode
rows = []
for version in ["absent", "count-one"]:
    src = a.work / version
    data = bytearray((a.versions / version).read_bytes())
    for off in [0x1008, 0x5008]:
        data[off:off+len(first)+1] = first+b"\0"
    for off in [0x101f, 0x502a]:
        data[off:off+len(second)+1] = second+b"\0"
    for off, index in [(0x3f94,31),(0x6f94,42)]:
        struct.pack_into("<II", data, off, 1, index)
    src.write_bytes(data)
    src.chmod(0o755)
    swap = data.copy()
    for off, idx in [(0x3f58,31),(0x6f58,42),(0x3f98,8),(0x6f98,8)]:
        struct.pack_into("<I", swap, off, idx)
    if version == "count-one":
        struct.pack_into("<I", swap, 0x55a4, 42)
    for label, pairs, expected in [
        ("swap", [(first,second),(second,first)], swap),
        ("reverse", [(second,first),(first,second)], swap),
        ("duplicate", [(first,first),(second,first),(first,second)], swap),
        ("inactive-replacement-character", [(replacement,first)], data),
        ("misleading-print", [(replacement,first),(first,second),(second,first)], swap)]:
        dst = a.work / (version+"."+label)
        sentinel = b"original destination"
        dst.write_bytes(sentinel)
        dst.chmod(0o755)
        opts = [x for old, new in pairs for x in [b"--replace-needed",old,new]]
        result = subprocess.run([a.editor,*opts,b"--output",dst,src], capture_output=True)
        assert src.read_bytes() == data
        out = dst.read_bytes()
        rows.append(dict(version=version, case=label, source_guest=run_guest(src), status=result.returncode,
                         guest=run_guest(dst) if result.returncode == 0 else None,
                         error=result.stderr.decode(errors="backslashreplace"), exact=out == expected,
                         sentinel=out == sentinel, options=[(x.hex(),y.hex()) for x,y in pairs]))
print(json.dumps(dict(editor=hashlib.sha256(a.editor.read_bytes()).hexdigest(),cases=rows),indent=2))
