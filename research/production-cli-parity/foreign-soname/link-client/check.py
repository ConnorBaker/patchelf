"""Link a new ARM ELF consumer to each generated zlib and inspect its emitted NEEDED."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser()
for arg in ("library", "upstream", "editor", "work"):
    p.add_argument("--"+arg, type=Path, required=True)
p.add_argument("--ld", default="ld")
a = p.parse_args()
a.work.mkdir()
source = a.library.read_bytes()
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(source) == "3be252240c726af7af9a54e385e660c6302e0d31610231340fa0da118efa252b"

def sections(b):
    base = struct.unpack_from("<I", b, 32)[0]
    stride, count = struct.unpack_from("<HH", b, 46)
    return [(base+i*stride, struct.unpack_from("<10I", b, base+i*stride)) for i in range(count)]

def runtime_sonames(data):
    base = struct.unpack_from("<I", data, 28)[0]
    stride, count = struct.unpack_from("<HH", data, 42)
    ph = [struct.unpack_from("<8I", data, base+i*stride) for i in range(count)]
    dyn, = [r for r in ph if r[0] == 2]
    dyn_file, = [r[1]+dyn[2]-r[2] for r in ph if r[0] == 1 and r[2] <= dyn[2]
                 and dyn[2]+dyn[4] <= r[2]+r[4]]
    assert dyn_file == dyn[1], "PT_DYNAMIC file offset disagrees with its LOAD backing"
    entries = []
    for i in range(dyn[1], dyn[1]+dyn[4], 8):
        tag, value = struct.unpack_from("<II", data, i)
        if tag == 0:
            break
        entries.append((tag, value))
    addr, = [v for t, v in entries if t == 5]
    size, = [v for t, v in entries if t == 10]
    pool, = [r[1]+addr-r[2] for r in ph if r[0] == 1 and r[2] <= addr and addr+size <= r[2]+r[4]]
    names = []
    for tag, offset in entries:
        if tag != 14:
            continue
        if offset >= size:
            names.append(dict(error="offset outside DT_STRSZ", offset=offset, size=size))
            continue
        stop = data.find(0, pool+offset, pool+size)
        names.append(dict(error="unterminated within DT_STRSZ") if stop < 0
                     else data[pool+offset:stop].decode("ascii"))
    return names

def link(file):
    out = a.work / (file.name + ".client")
    subprocess.run([a.ld, "-m", "armelf_linux_eabi", "--no-as-needed", "--allow-shlib-undefined",
                    "-shared", "-u", "zlibVersion", "-o", out, file.resolve()], check=True)
    b = out.read_bytes()
    sh = sections(b)
    _, dyn = next(s for s in sh if s[1][1] == 6)
    pool = sh[dyn[6]][1][4]
    result = []
    for i in range(dyn[4], dyn[4]+dyn[5], 8):
        tag, value = struct.unpack_from("<II", b, i)
        if tag == 0:
            break
        if tag == 1:
            result.append(b[pool+value:b.index(0,pool+value)].decode("ascii"))
    return result

sh = sections(source)
head, dyn = next(s for s in sh if s[1][1] == 6)
rows = dyn[4]
pool = sh[dyn[6]][1][4]
name_cell = next(i+4 for i in range(rows, rows+dyn[5], 8) if struct.unpack_from("<I", source,i)[0] == 14)
other = source.index(b"zlibVersion\0", pool, pool+sh[dyn[6]][1][5]) - pool
files = {"original":source}
for label in ("section", "runtime"):
    b = bytearray(source)
    duplicate = len(b)
    b.extend(b[rows:rows+dyn[5]])
    struct.pack_into("<I", b, head+16, duplicate)
    location = duplicate+name_cell-rows if label == "section" else name_cell
    struct.pack_into("<I", b, location, other)
    files[label] = bytes(b)

cases = {}
for label, data in files.items():
    src = a.work / (label+".so")
    src.write_bytes(data)
    record = dict(needed=link(src), runtime=runtime_sonames(data), sha256=sha(data), requests={})
    cases[label] = record
    for name in ("libz.so.1", "zlibVersion", "libz-0123456789abcdef.so.1"):
        for tool, exe in (("upstream",a.upstream),("lean",a.editor)):
            dst = a.work / (label+"-"+tool+"-"+name+".so")
            proc = subprocess.run([exe,"--set-soname",name,"--output",dst,src],capture_output=True)
            record["requests"][tool+" "+name] = (dict(status=0,needed=link(dst),runtime=runtime_sonames(dst.read_bytes())) if proc.returncode == 0
                else dict(status=proc.returncode,error=proc.stderr.decode().strip()))
            assert src.read_bytes() == data
print(json.dumps(dict(editor=sha(a.editor.read_bytes()),upstream=sha(a.upstream.read_bytes()),
                      ld=subprocess.check_output([a.ld,"--version"]).decode().splitlines()[0],
                      cases=cases),indent=2))
