"""Replay ordinary MIPS32LE fitting, growth and a shared version-filename control."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for arg in ("source", "libfoo", "libbar", "qemu", "sysroot", "lean", "cpp", "work"):
    parser.add_argument(arg, type=Path)
args = parser.parse_args()
args.work.mkdir()
env = {k: v for k, v in os.environ.items() if k not in ("LD_LIBRARY_PATH", "QEMU_SET_ENV")}
src = args.source.read_bytes()
assert src[:6] == b"\x7fELF\x01\x01" and struct.unpack_from("<H",src,18)[0] == 8


def digest(b):
    return hashlib.sha256(b).hexdigest()


def guest(path, libs=None):
    cmd = [args.qemu, "-L", args.sysroot]
    if libs:
        cmd += ["-E", "LD_LIBRARY_PATH="+str(libs)]
    r = subprocess.run([*cmd, path], env=env, capture_output=True, text=True)
    return {"exit": r.returncode, "stderr": r.stderr.strip()}


def put(path, data):
    with path.open("xb") as out:
        out.write(data)
    path.chmod(0o755)
    return path


def resources(folder):
    folder.mkdir(parents=True)
    shutil.copy2(args.libfoo, folder/"libfoo.so")
    shutil.copy2(args.libbar, folder/"libbar.so")


def edit(editor, source, request, out):
    r = subprocess.run([editor, "--force-rpath", "--set-rpath", request, "--output", out, source],
                       env=env, capture_output=True, text=True)
    return {"exit": r.returncode, "stderr": r.stderr.strip(), "created": out.exists()}


def move_and_run(binary):
    first = guest(binary)
    moved = binary.parent.with_name("relocated")
    binary.parent.rename(moved)
    return [first, guest(moved/binary.name)]


old = b"/nonexistent"
assert src.count(old+b"\0") == 1
at = src.index(old+b"\0")
ordinary = []
for folder in ("lib", "libs", "libss"):
    req = "$ORIGIN/" + folder
    for label, editor in (("lean", args.lean), ("cpp", args.cpp)):
        target = args.work / (folder+label) / "install" / "program"
        resources(target.parent/folder)
        row = edit(editor, args.source, req, target)
        row.update(editor=label, requested=req)
        if label == "cpp":
            assert row["exit"] == 0 and row["created"]
            if len(req) <= len(old):
                fit = bytearray(src)
                fit[at:at+len(old)] = req.encode().ljust(len(old), b"\0")
                assert fit == target.read_bytes()
            row["runs"] = move_and_run(target)
            assert [r["exit"] for r in row["runs"]] == [46, 46]
        else:
            assert row["exit"] == 1 and not row["created"]
        ordinary.append(row)

sh = struct.unpack_from("<I",src,32)[0]
stride, count = struct.unpack_from("<2H",src,46)
sections = [struct.unpack_from("<10I",src,sh+i*stride) for i in range(count)]
need, = [s for s in sections if s[1] == 0x6ffffffe]
dyn, = [s for s in sections if s[1] == 6]
assert dyn[6] == need[6]
pool = sections[need[6]][4]
field = need[4]+4
library = b"libc.so.6\0"
indices = [value for tag, value in struct.iter_unpack("<2I",src[dyn[4]:dyn[4]+dyn[5]])
           if tag == 1 and src[pool+value:pool+value+len(library)] == library]
live, = indices
assert struct.unpack_from("<I",src,field)[0] == live
raw = bytearray(src)
raw[at:at+len(old)] = b"/xxlibc.so.6"
struct.pack_into("<I",raw,field,at+3-pool)
root = args.work/"shared"
root.mkdir()
shared = put(root/"source.elf",raw)
request = "$ORIGIN/libs"
aliases = {}
for label in ("original", "lean", "cpp", "overwrite", "rebind"):
    binary = root/label/"install"/"program"
    resources(binary.parent/"libs")
    result = {}
    if label == "original":
        result["staged"] = guest(shared,binary.parent/"libs")
        assert result["staged"]["exit"] == 46
    elif label in ("lean", "cpp"):
        result = edit(args.lean if label=="lean" else args.cpp, shared, request, binary)
        assert result["created"] == (label == "cpp")
    else:
        data = bytearray(raw)
        data[at:at+len(old)] = request.encode()
        if label == "rebind":
            struct.pack_into("<I",data,field,live)
        put(binary,data)
    if binary.is_file():
        result["output_sha256"] = digest(binary.read_bytes())
        result["runs"] = move_and_run(binary)
        status = 46 if label=="rebind" else 127
        assert [r["exit"] for r in result["runs"]] == [status,status]
    aliases[label] = result
assert aliases["cpp"]["output_sha256"] == aliases["overwrite"]["output_sha256"]
print(json.dumps({"source":digest(src), "libfoo":digest(args.libfoo.read_bytes()),
    "libbar":digest(args.libbar.read_bytes()), "lean":digest(args.lean.read_bytes()),
    "cpp":digest(args.cpp.read_bytes()), "qemu":digest(args.qemu.read_bytes()),
    "version_filename_field":field,"independent_libc_string_index":live,
    "shared_libc_string_index":at+3-pool,"ordinary":ordinary,"shared":aliases},indent=2))
