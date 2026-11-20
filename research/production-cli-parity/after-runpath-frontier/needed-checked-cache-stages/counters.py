"""Reproduce the finite failure of source-only cache geometry on three aliasing inputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
for key in ("lean", "old-product", "new-product", "old-imports", "fixture", "output"):
    p.add_argument("--"+key, required=True, type=Path)
a = p.parse_args()
lean, old, new, imports, fixture, w = (x.resolve() for x in vars(a).values())
w.mkdir(exist_ok=False, parents=True)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def run(cmd, cwd, extra, ok=True):
    r = subprocess.run(list(map(str,cmd)),cwd=cwd,env=os.environ | extra,capture_output=True,text=True,timeout=90)
    if (r.returncode == 0) != ok:
        raise RuntimeError(r.stdout+r.stderr)
    return r.stdout+r.stderr

def library(product, research=None):
    b = product/"lean/.lake"
    paths = [b/"build/lib/lean", b/"packages/Cli/.lake/build/lib/lean"]
    return os.pathsep.join(map(str,([research] if research else []) + paths))

old_src = here.parent/"needed-runtime-cache-stages/CachedWitness.lean"
old_probe = w/"OldProbe.lean"
old_probe.write_bytes(old_src.read_bytes()+(here/"OldProbe.inc").read_bytes())
b = fixture.read_bytes()
ph,sh = struct.unpack_from("<QQ",b,32)
n,m = struct.unpack_from("<H", b,56)[0], struct.unpack_from("<H",b,60)[0]
j = next(j for j in range(m) if struct.unpack_from("<I",b,sh+j*64+4)[0]==7 and
         b[struct.unpack_from("<Q",b,sh+j*64+24)[0]+12:][:6] == b"NixOS\0")
off = struct.unpack_from("<Q",b,sh+j*64+24)[0]
i = next(i for i in range(n) if struct.unpack_from("<I",b,ph+i*56)[0]==4 and
         struct.unpack_from("<Q",b,ph+i*56+8)[0]==off)
sym = next(k for k in range(m) if struct.unpack_from("<I",b,sh+k*64+4)[0]==2)
variants={}
named=bytearray(b)
struct.pack_into("<I",named,ph+i*56,0)
struct.pack_into("<QQ",named,sh+j*64+24,0,4)
variants["named-section-at-magic"] = (named,0,"invalid ELF identification")
linked=bytearray(b)
struct.pack_into("<QQ",linked,sh+sym*64+24,54,24)
variants["runtime-symbol-at-shnum"] = (linked,1,"invalid ELF header table bounds")
other=bytearray(b)
other_ph = next(k for k in range(n) if k!=i and struct.unpack_from("<I",b,ph+k*56)[0]==4)
other_off = struct.unpack_from("<Q",b,ph+other_ph*56+8)[0]
struct.pack_into("<QQ",other,ph+other_ph*56+32,36,36)
struct.pack_into("<II",other,other_off,24,0)
struct.pack_into("<QQ",other,sh+sym*64+24,other_off-6,24)
variants["runtime-symbol-at-other-note"] = (other,1,"malformed mapped NOTE extent")
rows={}
for label,(src,count,why) in variants.items():
    row=w/label;row.mkdir()
    (row/"input").write_bytes(src)
    before=run([lean,"-DwarningAsError=true",old_probe],row,dict(LEAN_PATH=library(old,imports),NEEDED_INPUT="input",MID_OUTPUT="old-mid"))
    assert before.strip()==str(j)
    mid=(row/"old-mid").read_bytes()
    current=run([lean,"-DwarningAsError=true",here/"CounterProbe.lean"],row,dict(LEAN_PATH=library(new),NEEDED_INPUT="input"))
    assert current.strip()==f'(({j}, {count}), "{why}")',current
    (row/"destination").write_bytes(b"preexisting destination")
    actual=run([new/"lean/.lake/build/bin/patchelf","--replace-needed","libalpha.so","alpha.so","--output","destination","input"],row,{},ok=False)
    assert why in actual and (row/"destination").read_bytes()==b"preexisting destination"
    if label=="runtime-symbol-at-shnum":
        assert struct.unpack_from("<HH",mid,60)==(26,26)
    elif label=="runtime-symbol-at-other-note":
        assert struct.unpack_from("<I",src,other_off)[0]==24 and struct.unpack_from("<I",mid,other_off)[0]==0
    else:
        assert mid[:4]==bytes(4)
    rows[label]=dict(source=sha(src),historicalCacheRoom=j,historicalRemoved=sha(mid),
                     currentOwner=j,currentNotes=count,currentRefusal=why,publicSentinel=True)
(w/"receipt.json").write_text(json.dumps(dict(base=sha(b),cases=rows),indent=2)+"\n")
