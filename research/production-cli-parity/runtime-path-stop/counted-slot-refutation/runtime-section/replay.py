"""Compare runtime byte observations across nominal section descriptions on AArch64."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import tarfile

p = ArgumentParser(description=__doc__)
p.add_argument("editor", type=Path)
p.add_argument("dest", type=Path)
args = p.parse_args()
args.dest.mkdir(exist_ok=False)
here = Path(__file__).resolve().parent
reader = args.dest.resolve() / "object"
subprocess.run(["cc", "-Wall", "-Wextra", "-Werror", here.parent / "dynamic-owner.c", "-ldl", "-o", reader], check=True)
with tarfile.open(here.parent.parent / "counted-path-request/sources.tar.gz") as archive:
    source = bytearray(archive.extractfile("p1m0.so").read())
assert sha256(source).hexdigest() == "9ddf300795a2abf0b8c55cfe423de6e7aa141f3397b0b0cf9366347096ae4781"
# Exact fixture positions. Extend RX to hold two ELF64 symbol rows and point
# the mapped DYNAMIC at them. Preserve the original section DYNSYM verbatim.
struct.pack_into("<QQ", source, 96, 552, 552)
source[504:552] = source[368:416]
struct.pack_into("<BBHQQ", source, 528+4, 17, 0, 3, 455, 1)
assert struct.unpack_from("<QQ", source, 73536) == (6,368)
struct.pack_into("<Q", source, 73544, 504)
assert sha256(source).hexdigest() == "f73f969f9e33890d92177f37ac4b3a6ff4e3c8eaa5dea30017a61c6a9cdefd82"
operand = args.dest.resolve() / "operand"
operand.write_bytes(b"/p\0tail\xff")
results = []
for label, kind, flags in [("original", None, None), ("backed", 1, 2), ("nobits", 8, 2), ("nonalloc", 1, 0)]:
    data = bytearray(source)
    if kind is not None:
        shoff, = struct.unpack_from("<Q", data, 40)
        count, = struct.unpack_from("<H", data, 60)
        at = shoff+64*count
        assert not any(data[at:at+64])
        struct.pack_into("<H", data, 60, count+1)
        struct.pack_into("<II4QII2Q", data, at, 0,kind,flags,455,455,1,0,0,1,0)
        struct.pack_into("<H", data, 528+6, count)
    src = args.dest.resolve() / (label+".so")
    src.write_bytes(data)
    old = subprocess.check_output([reader, src], text=True).strip()
    assert old == "39 105"
    for force in (False, True):
        out = args.dest.resolve() / f"{label}-{force}.so"
        flags = ["--force-rpath"] if force else []
        cmd = subprocess.run([args.editor.resolve(), *flags, "--set-rpath", "@"+str(operand), "--output", out, src], capture_output=True)
        row = dict(source=label, input_sha=sha256(data).hexdigest(), force=force, old=old, status=cmd.returncode, stderr=cmd.stderr.decode())
        if cmd.returncode == 0:
            row.update(new=subprocess.check_output([reader, out],text=True).strip(), output_sha=sha256(out.read_bytes()).hexdigest())
        if label == "nobits":
            # These two original rows share a pool. Offset 40 leaves the
            # retained object at 39 untouched and provides eight writable bytes.
            alternative = bytearray(data)
            stored = operand.read_bytes()+b"\0"
            alternative[416+40:416+40+len(stored)] = stored
            tag = 15 if force else 29
            for pos in (65312,73584):
                struct.pack_into("<QQ", alternative, pos, tag, 40)
            witness = args.dest.resolve() / f"witness-{force}.so"
            witness.write_bytes(alternative)
            path_reader = args.dest.resolve() / "path"
            if not path_reader.exists():
                path_source = here.parent.parent / "public-symbol-choice/mapped-paths/path.c"
                subprocess.run(["cc", "-Wall", "-Wextra", "-Werror", path_source, "-ldl", "-o", path_reader], check=True)
            repeat = args.dest.resolve() / f"witness-checked-{force}.so"
            subprocess.run([args.editor.resolve(), *flags, "--set-rpath", "@"+str(operand), "--output", repeat, witness], check=True)
            path = subprocess.check_output([path_reader, witness],text=True).strip()
            value = subprocess.check_output([reader,witness],text=True).strip()
            assert repeat.read_bytes() == alternative and value == old and path == f"{tag} /p"
            row["alternative"] = dict(sha=sha256(alternative).hexdigest(), path=path, object=value, repeated_identically=True)
        results.append(row)
print(json.dumps(dict(editor=sha256(args.editor.read_bytes()).hexdigest(),results=results),indent=2))
