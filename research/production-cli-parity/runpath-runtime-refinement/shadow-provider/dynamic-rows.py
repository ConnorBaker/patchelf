"""Exercise sorted i386 LOADs with distinct section and runtime DYNAMIC rows."""
import argparse
import hashlib
import runpy
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for name in ("source", "directory", "qemu", "sysroot", "editor"):
    parser.add_argument(name, type=Path)
args = parser.parse_args()
work = args.directory.resolve()
work.mkdir(exist_ok=False)
for provider in ("a", "b"):
    shutil.copytree(args.source.parent / provider, work / provider)
env = {k: v for k, v in os.environ.items() if not k.startswith(("LD_", "QEMU_"))}

def run(*cmd):
    result = subprocess.run(cmd, env=env, capture_output=True)
    return dict(status=result.returncode, stdout=result.stdout.decode().strip(),
                stderr=result.stderr.decode().strip())

def digest(data):
    return hashlib.sha256(data).hexdigest()

origins = runpy.run_path(str(Path(__file__).with_name("read-origins.py")))["origins"]

def probe(path):
    # Resolve the seventh ordinary symbol name through its own linked string table.
    raw = path.read_bytes()
    shoff, = struct.unpack_from("<I", raw, 32)
    width, count = struct.unpack_from("<HH", raw, 46)
    sections = [struct.unpack_from("<10I", raw, shoff+i*width) for i in range(count)]
    symtab, = [s for s in sections if s[1] == 2]
    strtab = sections[symtab[6]]
    name, = struct.unpack_from("<I", raw, symtab[4] + 7*symtab[9])
    begin = strtab[4]+name
    symbol = raw[begin:raw.index(0, begin, strtab[4]+strtab[5])].decode()
    reads = origins(path)
    return dict(sha256=digest(raw), static_name=symbol, section=reads["section_text"],
                runtime=reads["runtime_text"], query=run(args.editor, "--print-rpath", path),
                guest=run(args.qemu, "-L", args.sysroot, path)["status"])

# Source is the static-name fixture with both old and requested strings already present.
data = bytearray(args.source.read_bytes())
phoff, = struct.unpack_from("<I", data, 28)
size, count = struct.unpack_from("<HH", data, 42)
assert size == 32 and len(data) == 0x6000
slots = list(range(phoff, phoff + count*size, size))
rows = [list(struct.unpack_from("<8I", data, s)) for s in slots]
rw, = [r for r in rows if r[0] == 1 and r[2] == 0xaf54]
assert rw[4:6] == [0xb0, 0xb0]
rw[4:6] = [0xa0, 0xa0]  # The original LOAD now ends exactly after DYNAMIC.
stack, = [r for r in rows if r[0] == 0x6474e551]
stack[:] = [1, 0x6ff4, 0xaff4, 0xaff4, 16, 16, 6, 4096]  # Own the GOT.
data.extend(data[0x3000:0x4004])
loads = sorted((r for r in rows if r[0] == 1), key=lambda r:r[2])
assert all(a[2]+a[5] <= b[2] for a,b in zip(loads, loads[1:]))
assert all(r[1]%4096 == r[2]%4096 and r[7] == 4096 for r in loads)
ordered = iter(loads)
for off,row in zip(slots,rows):
    struct.pack_into("<8I", data, off, *(next(ordered) if row[0] == 1 else row))

nominal, loaded = 0x3f60, 0x6f60
for off in (nominal, loaded):
    assert struct.unpack_from("<II",data,off-4)==(29,21)
# A static symbol refers to the suffix of the old text on the mapped pool page.
results = {}
for label, a, b in (("aa",21,21),("ab",21,31),("ba",31,21),("bb",31,31)):
    raw = bytearray(data)
    struct.pack_into("<I",raw,nominal,a)
    struct.pack_into("<I",raw,loaded,b)
    path = work/label
    path.write_bytes(raw)
    path.chmod(0o755)
    case = dict(original=probe(path), requests={})
    for request in ("a","b"):
        dst=work/(label+"-"+request)
        shutil.copy2(path,dst)
        case["requests"][request] = dict(edit=run(args.editor,"--set-rpath","$ORIGIN/"+request,dst),
                                         output=probe(dst))
    results[label]=case
print(json.dumps(dict(editor=digest(args.editor.read_bytes()), input=digest(args.source.read_bytes()),
                      load_rows=loads, nominal=nominal, loaded=loaded, cases=results), indent=2))
