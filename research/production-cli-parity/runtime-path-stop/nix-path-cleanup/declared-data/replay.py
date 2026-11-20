"""Elect the old Nix hash through a declared read-only data export, on native AArch64."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

p = argparse.ArgumentParser(description=__doc__)
for arg in ["base", "out", "scanner", "path_reader"]:
    p.add_argument("--"+arg.replace("_","-"), required=True, type=Path)
p.add_argument("--candidate", required=True, help="Nix store basename")
p.add_argument("--editor", required=True, type=Path, action="append")
a = p.parse_args()
a.out.mkdir(exist_ok=False)
data = a.base.read_bytes()
key = a.candidate.split("-",1)[0].encode()
assert len(key) == 32
sha = lambda b: hashlib.sha256(b).hexdigest()
off, = struct.unpack_from("<Q", data, 40)
step, count = struct.unpack_from("<HH", data, 58)
rows = [struct.unpack_from("<II4QII2Q", data, off+i*step) for i in range(count)]
sym, = [s for s in rows if s[1] == 11]
pool = rows[sym[6]]
raw_pool = data[pool[4]:pool[4]+pool[5]]
index = raw_pool.index(key)
assert sym[9] == 24 and sym[5] == 48 and data[sym[4]+24+4] == 18
name, = struct.unpack_from("<I", data, sym[4]+24)
assert raw_pool[name:].split(b"\0",1)[0] == b"stub"
dyn, = [s for s in rows if s[1] == 6]
assert dyn[6] == sym[6]
entries = {}
for at in range(dyn[4],dyn[4]+dyn[5],16):
    tag, val = struct.unpack_from("<QQ", data, at)
    if tag == 0:
        break
    entries[tag] = at,val
assert raw_pool[entries[14][1]:].split(b"\0",1)[0] == b"$ORIGIN/new"

def observe(file, length):
    reader = "import ctypes as c,sys;lib=c.CDLL(sys.argv[1]);print(bytes((c.c_ubyte*int(sys.argv[2])).in_dll(lib,'stub')).hex())"
    object_bytes = subprocess.check_output([sys.executable,"-c",reader,file.resolve(),str(length)],text=True).strip()
    refs = subprocess.check_output([a.scanner,file,a.candidate],text=True).splitlines()
    assert refs in ([],[a.candidate])
    return dict(sha256=sha(file.read_bytes()), export_bytes=object_bytes, old_reference=bool(refs),
                path=subprocess.check_output([a.path_reader,file.resolve()],text=True).strip())

report = {"linker_source":sha(data), "scanner":sha(a.scanner.read_bytes()), "cases":{}}
for n in (32,31):
    start = index+32-n
    before = bytearray(data)
    struct.pack_into("<BBHQQ", before, sym[4]+24+4, 17,0,sym[6],pool[3]+start,n)
    source = a.out/f"object-{n}.so"
    source.write_bytes(before)
    record = {"source":observe(source,n)}
    for flag,tag in (("default",29),("force",15)):
        for ed in a.editor:
            label = sha(ed.read_bytes())
            dst = a.out/f"{n}-{flag}-{label[:8]}.so"
            opts = ["--force-rpath"] if tag == 15 else []
            r = subprocess.run([ed,*opts,"--set-rpath","$ORIGIN/new","--output",dst,source],capture_output=True)
            record[flag+"-"+label] = observe(dst,n) if r.returncode==0 else {"error":r.stderr.decode()}
        alternative = bytearray(before)
        struct.pack_into("<QQ", alternative, entries[29][0], tag,entries[14][1])
        if n == 31:
            alternative[pool[4]+index] = 0
        dst = a.out/f"{n}-{flag}-alternative.so"
        dst.write_bytes(alternative)
        x = observe(dst,n)
        assert x["export_bytes"] == record["source"]["export_bytes"] and x["old_reference"] == (n==32)
        assert x["path"] == str(tag)+" $ORIGIN/new"
        record[flag+"-alternative"] = x
    report["cases"][n] = record
(a.out/"report.json").write_text(json.dumps(report,indent=2)+"\n")
