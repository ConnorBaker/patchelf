"""Recheck the mover's sparse source certificate on an already built normal product."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from schedule import generate

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("sdk", type=Path, help="Lean 4.29.1 bin directory")
p.add_argument("product", type=Path, help="candidate lean/ directory with Lake build, or verified flat lower")
p.add_argument("conda", type=Path, help="original handheld environment lib directory")
a = p.parse_args()
here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=here, text=True).strip())
lower = a.product.resolve()
lib = lower/".lake/build/lib/lean" if (lower/".lake").exists() else lower
sdk = a.sdk.resolve()
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
record = json.loads(gzip.decompress((here/"bindings.json.gz").read_bytes()))

def verify(where, name, row, source):
    assert sha(source) == row["sourceSHA"], name
    for ext, h in row["facets"].items():
        assert sha(where.joinpath(*name.split(".")).with_suffix(ext)) == h, (name, ext)

for name, row in record.items():
    if name.startswith("Patchelf."):
        verify(lib,name,row,lower.joinpath(*name.split(".")).with_suffix(".lean"))

def old_path_dangling(src, dst):
    b = bytearray(src.read_bytes())
    so, = struct.unpack_from("<Q",b,40)
    stride, n = struct.unpack_from("<HH",b,58)
    u = lambda at: struct.unpack_from("<Q",b,at)[0]
    for i in range(n):
        row = so+i*stride
        if struct.unpack_from("<I",b,row+4)[0] == 6:
            link, = struct.unpack_from("<I",b,row+40)
            for at in range(u(row+24),u(row+24)+u(row+32),16):
                if u(at) in (15,29):
                    struct.pack_into("<Q",b,at+8,u(so+link*stride+32))
                    dst.write_bytes(b)
                    return
    raise ValueError("no path row")

with tempfile.TemporaryDirectory(prefix="move-source-") as temp:
    d = Path(temp)
    env = os.environ | {"LEAN_PATH": f"{d}:{lib}", "PATH": f"{sdk}:{os.environ['PATH']}"}
    def lean(*args):
        return subprocess.run([sdk/"lean","-DwarningAsError=true",*args],cwd=d,env=env,check=True)
    generate((lower/"Patchelf/Elf/MappedPathSet.lean").read_text(),d/"Schedule.lean")
    hist = subprocess.check_output(["git","cat-file","blob","cfb31c8a5d56a30571e7fef3395ae3bd4171a711"],cwd=repo,text=True)
    (d/"Symbols.lean").write_text(hist.replace("import ImportReadings","import Names").replace(" VersionSupport.PoolRecords","")
        .replace("((StringTable.mk pool).appendPathBytes text).bytes","(pool ++ text)")
        .replace("appends (StringTable.mk pool) text _ v hv","Research.ProductionInsertion.retained_pool_read pool text _ v hv"))
    for name in ("Schedule","Link","Names","Symbols","Placed","Observer","World","Source","SymbolOwner","Cases"):
        s = d/(name+".lean")
        if not s.exists():
            shutil.copyfile(here/s.name,s)
        lean("-o",name+".olean",s.name)
        verify(d,name,record[name],s)
        deps = subprocess.check_output([sdk/"lean","--deps",s.name],env=env,cwd=d,text=True).splitlines()
        known = {str(p.joinpath(*n.split(".")).with_suffix(".olean")): n for n in record for p in (d,lib)}
        assert sorted(known[x] for x in deps if x in known) == sorted(record[name]["direct"]), name
    for root in ("Link","SymbolOwner","Cases"):
        subprocess.run([sdk/"leanchecker",root],cwd=d,env=env,check=True)
    inputs = json.loads((here/"controls.json").read_text())
    for name,h in inputs.items():
        src = a.conda.resolve()/name
        assert sha(src) == h["source"]
        out = d/(name+".first")
        lean("--run","Cases.lean","good",src,out)
        assert sha(out) == h["first"]
    zstd = a.conda.resolve()/"libzstd.so.1.5.7"
    old_path_dangling(zstd,d/"dangling")
    lean("--run","Cases.lean","dangling",d/"dangling",d/"unused")
    print("Both original schedules and first-image digests matched.")
