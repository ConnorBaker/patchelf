"""Check the chart on the archived GNU strip layouts and the actual i386 fixture bytes."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
REF = "22c7383239b521b2f0cdf249ddb52704761bcda5"
NIX = ROOT / "research/compact-editor/raw-argv/x86-host/upstream-scripts/resident-7913"
I386 = ROOT / "research/compact-editor/armhf-interpreter-prefix/joint-placement/one-window/zero-exposure"


def entry(kind, pos, va, filesz, memsz, flags, align, **_):
    return f"⟨0,{kind},⟨{pos},{filesz}⟩,{va},{memsz},{flags},{align},0⟩"


def rows(name, records):
    return f"def {name} : Array Entry := #[{','.join(records)}]"


def check_nix():
    phases = json.loads(gzip.decompress((NIX / "results.json.gz").read_bytes()))["card"]["phases"]
    result = []
    for number, (label, phase) in enumerate(phases.items()):
        source = phase["source"]
        headers = source["loads_and_phdr"]
        table = next(r for r in headers if r["kind"] == 6)
        pos, va = source["phoff"], table["va"]
        n = source["phnum"] * source["phentsize"]
        assert pos == table["pos"] and n == table["filesz"] == 784
        owner, = (i for i,r in enumerate(headers) if r["kind"] == 1 and
                  r["va"] <= va and va+n <= r["va"]+r["filesz"])
        first = next(i for i,r in enumerate(headers) if r["kind"] == 1)
        name = f"nix{number}"
        result.append(rows(name, [entry(**r) for r in headers]))
        result.append(f"#guard filePagesWith {name} 4096 (fun f => f &&& 4 != 0) {pos} {va} {n}")
        result.append(f"#guard translation (getElem {name} {owner} (by decide)) {va} {va+n} {va} == {pos}")
        result.append(f"#guard translation (getElem {name} {owner} (by decide)) {va} {va+n} {va+n-1} == {pos+n-1}")
        expected = "false" if "lean-stripped" in label else "true"
        result.append(f"#guard ((translation (getElem {name} {first} (by decide)) {va} {va+n} {va} == {pos}) == {expected})")
        print(f"{label}: PHT {va:#x} + {n}, file {pos:#x}; first LOAD predicts it: {expected}")
    return result


def check_i386(work):
    runpy.run_path(str(I386 / "replay.py"))["fixtures"](work)
    archived = {k: (digest, int(rx), int(rw)) for k, _, digest, _, rx, rw in
                (line.split() for line in (I386 / "alias.txt").read_text().splitlines())}
    rx, rw, pos = 0x804865c, 0x804965c, 1628
    result = []
    for label,name,backed in [("four-source","orig",False),("four-narrow","narrow",True)]:
        src = (work / label).read_bytes()
        digest, rxb, rwb = archived[label]
        assert hashlib.sha256(src).hexdigest() == digest and src[pos] == rxb
        assert (rxb, rwb) == ((0, 0) if backed else (32, 0))
        base = struct.unpack_from("<I",src,28)[0]
        stride,count = struct.unpack_from("<HH",src,42)
        headers = [struct.unpack_from("<8I",src,base+i*stride) for i in range(count)]
        result.append(rows(name,[entry(k,p,v,f,m,flags,a) for k,p,v,_,f,m,flags,a in headers]))
        for va in (rx,rw):
            chosen = max(i for i,(k,_,v,_,_,m,_,_) in enumerate(headers) if
                         k == 1 and m > 0 and v//4096 <= va//4096 <= (v+m-1)//4096)
            result.append(f"#guard translation (getElem {name} {chosen} (by decide)) {va} {va+1} {va} == {pos}")
            expected = "true" if va == rx or backed else "false"
            result.append(f"#guard ((filePagesWith {name} 4096 (fun f => f &&& 4 != 0) {pos} {va} 1) == {expected})")
        print(f"{label}: affine position at both addresses {pos}; RW file-backed: {backed}; guest reads {rxb}, {rwb}")
    result.append(f"example (e : PartialEquiv ℤ ℤ) (a : ({rx}:ℤ) ∈ e.source) (b : ({rw}:ℤ) ∈ e.source) "
                  f"(found : e {rx} = {pos}) : e {rw} ≠ {pos} := noJointInverse e _ _ _ (by decide) a b found")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("mathlib", type=Path)
    args = parser.parse_args()
    lean, mathlib = args.lean.resolve(), args.mathlib.resolve()
    assert subprocess.check_output(["git","-C",mathlib,"rev-parse","HEAD"],text=True).strip() == "25af27fb7047bced697eba2c9c7932584be12c21"
    with TemporaryDirectory(prefix="patchelf-chart-") as ws:
        work = Path(ws)
        (work/"Editor").mkdir()
        base = work/"Editor/Header.lean"
        base.write_bytes(subprocess.check_output(["git","-C",ROOT,"show",f"{REF}:editor/Editor/Header.lean"]))
        libraries = [work, mathlib/".lake/build/lib/lean", *sorted((mathlib/".lake/packages").glob("*/.lake/build/lib/lean"))]
        env = dict(os.environ, PATH=str(lean.parent)+os.pathsep+os.environ["PATH"], LEAN_PATH=os.pathsep.join(map(str,libraries)))
        subprocess.run([lean,"-o","Editor/Header.olean","Editor/Header.lean"],cwd=work,env=env,check=True)
        checks = [*check_nix(),*check_i386(work)]
        (work/"Replay.lean").write_text((HERE/"Translation.lean").read_text() + "\n" + "\n".join(checks))
        subprocess.run([lean,"-o","Replay.olean","Replay.lean"],cwd=work,env=env,check=True)
        inventory = ROOT/"research/lean-api-audits/needed-publication-wp/Imports.lean"
        subprocess.run([lean,"--run",inventory,"Editor.Header","Replay"],cwd=work,env=env,check=True)
        base_modules = set((work/"Editor.Header.imports").read_text().splitlines()) - {"Editor.Header"}
        chart_modules = set((work/"Replay.imports").read_text().splitlines()) - {"Editor.Header","Replay"}
        extra = chart_modules-base_modules
        print(f"Imported upstream modules: baseline Header {len(base_modules)}, with chart {len(chart_modules)}, additional {len(extra)}, mathlib {sum(n.startswith('Mathlib.') for n in extra)}.")
    print("Lean accepted all chart, reader and injectivity checks.")


if __name__ == "__main__":
    main()
