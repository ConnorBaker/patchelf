"""Build genuine versioned i386 providers and compare both elected DYNAMIC tables."""
import argparse
import hashlib
import json
import os
import struct
import subprocess
from pathlib import Path

p = argparse.ArgumentParser()
for arg in ("source", "provider-objects", "cross-prefix", "qemu", "editor", "work"):
    p.add_argument("--" + arg, required=True, type=Path)
args = p.parse_args()
work = args.work.resolve()
work.mkdir(parents=True, exist_ok=False)
(work / "a").mkdir()
(work / "version.map").write_text("VER_1 { global: choice; local: *; };\n")
env = dict(os.environ, LD_LIBRARY_PATH=str(args.cross_prefix / "usr/lib/aarch64-linux-gnu"))
for name, directory in [("libchoice.so", "a"), ("other.so", "b")]:
    subprocess.run([args.cross_prefix / "usr/bin/i686-linux-gnu-ld", "--build-id=none",
                    "--version-script", work / "version.map", "-shared", "-soname", name,
                    "-o", work / "a" / name, args.provider_objects / directory / "lib.o"], check=True, env=env)

def guest(file):
    proc = subprocess.run([args.qemu, "-L", args.cross_prefix / "usr/i686-linux-gnu", file],
                          capture_output=True)
    return dict(code=proc.returncode, error=proc.stderr.decode(errors="backslashreplace"))

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write(path, data):
    path.write_bytes(data)
    path.chmod(0o755)

def word(data, pos):
    return struct.unpack_from("<I", data, pos)[0]

def fixture(count):
    data = bytearray(args.source.read_bytes())
    if count is None:
        return data
    for pos, tag, val in [(0x6fc4, 0x6ffffffe, 0x85a0), (0x6fcc, 0x6fffffff, count),
                          (0x6fd4, 0x6ffffff0, 0x85e0)]:
        struct.pack_into("<II", data, pos, tag, val)
    struct.pack_into("<HHIII", data, 0x55a0, 1, 1, 8, 16, 0)
    struct.pack_into("<IHHII", data, 0x55b0, 0x005aa821, 0, 2, 52, 0)
    struct.pack_into("<HH", data, 0x55e0, 0, 2)
    data[0x5034:0x503a] = b"VER_1\0"
    struct.pack_into("<I", data, 0x6f88, 58)
    return data

reports = []
for label, count in [("absent", None), ("count-one", 1), ("count-zero", 0)]:
    data = fixture(count)
    src, dest, fix = [work / (label + suffix) for suffix in ("", ".edited", ".corrected")]
    write(src, data)
    sentinel = b"destination sentinel"
    write(dest, sentinel)
    proc = subprocess.run([args.editor, "--replace-needed", "libchoice.so", "other.so", "--output", dest, src],
                          capture_output=True)
    assert src.read_bytes() == data
    row = dict(label=label, source=digest(data), source_guest=guest(src), status=proc.returncode,
               stderr=proc.stderr.decode(errors="backslashreplace"), sentinel=dest.read_bytes() == sentinel)
    if proc.returncode == 0:
        result = bytearray(dest.read_bytes())
        row.update(output=digest(result), output_guest=guest(dest),
                   section_needed=word(result, 0x3f58), mapped_needed=word(result, 0x6f58))
        if count is not None:
            row.update(vn_file=word(result, 0x55a4))
            struct.pack_into("<I", result, 0x55a4, 42)
            write(fix, result)
            row.update(corrected=digest(result), corrected_guest=guest(fix))
    reports.append(row)
print(json.dumps(dict(source=digest(args.source.read_bytes()), editor=digest(args.editor.read_bytes()),
                      providers={p.name: digest(p.read_bytes()) for p in (work / "a").iterdir()},
                      cases=reports), sort_keys=True, indent=2))
