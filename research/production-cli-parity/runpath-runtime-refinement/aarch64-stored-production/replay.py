"""Compare ordinary public outputs through the same ELF observations."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

ap = argparse.ArgumentParser()
for arg in ("authority","baseline","candidate","cpp","lake","mathlib","out"):
    ap.add_argument("--" + arg, type=Path, required=True)
a = ap.parse_args()
out = a.out.resolve()
out.mkdir(parents=True, exist_ok=False)
here = Path(__file__).resolve().parent
sources = a.authority / "ordinary controls"
requests = json.loads((a.authority / "literal-source.json").read_text())
original = json.loads((a.authority / "ordinary.json").read_text())
binaries = {"baseline":a.baseline, "candidate":a.candidate, "cpp":a.cpp}
hashfile = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
results = {}
observations = []
expected = []
def add(src, target, text, wanted, kind):
    observations.extend([src,target,text])
    expected.append((str(target),wanted,kind))
def edit(exe, flags, dest, src):
    r = subprocess.run([exe,*flags,"--output",dest,src],capture_output=True,timeout=30)
    return dict(status=r.returncode,stderr=r.stderr.decode(),output=hashfile(dest) if dest.exists() else None)

for c in requests:
    name = next(n for n,d in original.items() if d["text"] == c["text"] and d["source"] == c["source"])
    ref = sources/name
    src = ref/"source"
    assert hashfile(src) == c["source"]
    d = out/name
    d.mkdir()
    results[name] = {}
    for key, exe in binaries.items():
        first = d/(key+"-set")
        last = d/(key+"-remove")
        set_result = edit(exe,["--set-rpath",c["text"]],first,src)
        removed = edit(exe,["--remove-rpath"],last,first) if first.exists() else {}
        results[name][key] = [set_result,removed]
        if key != "cpp":
            assert set_result["status"] == removed["status"] == 0
            add(src,first,c["text"],True,"set")
            add(src,last,c["text"],True,"remove")
    add(src,ref/"middle",c["text"],True,"set")
    add(src,ref/"removed",c["text"],True,"remove")

def u64(b,p):
    return struct.unpack_from("<Q",b,p)[0]
def name_variant(source):
    b = bytearray(source)
    sh = u64(b,40)
    index = struct.unpack_from("<H",b,62)[0]
    section = sh+64*index
    off,length = u64(b,section+24),u64(b,section+32)
    j = b.index(b".dynstr\0",off,off+length)
    b[j:j+7] = b".DYNSTR"
    return b
for name,branch,text in [("bluetooth","stored","libc.so.6"),("apt","vacant","$ORIGIN/lib"),
                         ("now-2072","jmprel","$ORIGIN/lib"),("apt","stored","libc.so.6"),
                         ("bluetooth","stored","bc.so.6")]:
    d = out/(name+"-"+branch+"-"+text.replace("/","_"))
    d.mkdir()
    src = d/"source"
    src.write_bytes(name_variant((sources/name/"source").read_bytes()))
    env = dict(os.environ,LEAN_PATH=str(a.authority.resolve()/"imports"))
    witness = a.authority.resolve()/"repo/research/production-cli-parity/runpath-runtime-refinement/packaging-default-role/source-witness/NormalSourceWitness.lean"
    q = subprocess.run([a.lake,"env","lean","--run",witness,branch,src,text],cwd=a.mathlib,env=env,capture_output=True)
    assert q.returncode == 0, q.stderr
    results[d.name] = {"source":hashfile(src),"witness":q.stdout.decode().strip()}
    for key,exe in binaries.items():
        target = d/(key+"-set")
        rec = edit(exe,["--set-rpath",text],target,src)
        results[d.name][key] = rec
        assert (rec["status"] == 0) == (key == "candidate" and branch == "stored"), (d,key,rec)
        if rec["status"] == 0:
            add(src,target,text,True,"set")
            rec["changedOffsets"] = [i for i,(x,y) in enumerate(zip(src.read_bytes(),target.read_bytes())) if x!=y]
            assert src.stat().st_size == target.stat().st_size
            if name == "apt":
                native = subprocess.run(["/lib/ld-linux-aarch64.so.1",target,"--version"],capture_output=True)
                assert native.returncode == 0 and b"apt " in native.stdout
                rec["native"] = native.stdout.decode().strip()
            remove = edit(exe,["--remove-rpath"],d/"candidate-remove",target)
            rec["separateRemove"] = remove
    if name == "bluetooth" and text == "libc.so.6":
        target = d/"candidate-set"
        altered = bytearray(target.read_bytes())
        sh = u64(altered,40)
        nc = struct.unpack_from("<H",altered,60)[0]
        sym = next(sh+64*i for i in range(nc) if struct.unpack_from("<I",altered,sh+64*i+4)[0]==11)
        start, size = u64(altered,sym+24), u64(altered,sym+32)
        i = next(i for i in range(1,size//24) if struct.unpack_from("<I",altered,start+24*i)[0]!=0)
        struct.pack_into("<I",altered,start+24*i,0)
        bad = d/"symbol-name-change"
        bad.write_bytes(altered)
        add(src,bad,text,False,"set")
        stale = bytearray(src.read_bytes())
        struct.pack_into("<I",stale,sym+40,0)
        corrupt = d/"unlinked"
        corrupt.write_bytes(stale)
        dest = d/"sentinel"
        dest.write_bytes(b"unchanged")
        rec = edit(a.candidate,["--set-rpath",text],dest,corrupt)
        assert rec["status"] and dest.read_bytes()==b"unchanged"
        results[d.name]["unlinked"] = rec

r = subprocess.run([a.lake,"env","lean","--run",here/"Observe.lean",*observations],
                   cwd=a.mathlib,env=env,capture_output=True,timeout=600)
assert r.returncode == 0,r.stderr
lines = r.stdout.decode().splitlines()
for target,names,kind in expected:
    i = lines.index(target)
    checks = lines[i+1:i+7]
    assert any(x.startswith("names="+str(names).lower()+" ") for x in checks),(target,checks)
    assert any(("paths=true" if kind=="set" else "absent=true") in x and "otherEntries=true" in x for x in checks),(target,checks)
    if names:
        assert all(x.endswith("=true") for x in checks[:4]),(target,checks)
(out/"observations.txt").write_text(r.stdout.decode())
(out/"results.json").write_text(json.dumps(dict(binaries={k:hashfile(v) for k,v in binaries.items()},observations=len(expected),cases=results),indent=2)+"\n")
