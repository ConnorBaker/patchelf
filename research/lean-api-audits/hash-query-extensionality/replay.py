"""Run from a checkout containing the historical hash controls (920a4a56)."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

args = argparse.ArgumentParser()
args.add_argument("mathlib", type=Path)
args.add_argument("lean436", type=Path)
args.add_argument("lean429", type=Path)
a = args.parse_args()
here = Path(__file__).resolve().parent
repo = here.parents[2]
mathlib = a.mathlib.resolve()
lean = a.lean436.resolve()
other = a.lean429.resolve()
raw = repo / "lean/Patchelf/Elf/SymbolLookup.lean"
with tempfile.TemporaryDirectory() as work:
    w = Path(work)
    with tarfile.open(here / "historical-sources.tar.gz") as archive:
        archive.extractall(w, filter="data")
    dest = w / "Patchelf/Elf"
    dest.mkdir(parents=True)
    path = [w, mathlib / ".lake/build/lib/lean",
            *sorted(mathlib.glob(".lake/packages/*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,path)))
    def run(cmd):
        subprocess.run(cmd, cwd=w, env=env, check=True)
    strict = ["-DmaxHeartbeats=200000", "-DwarningAsError=true"]
    for rel,digest in json.loads((here / "historical-sources.json").read_text()).items():
        p = w / Path(rel).name
        assert hashlib.sha256(p.read_bytes()).hexdigest() == digest
        run([lean,"-o",p.with_suffix(".olean"),p])
    oldlib = w / "oldlib"
    (oldlib / "Patchelf/Elf").mkdir(parents=True)
    for src,root,output in [(raw,repo/"lean",oldlib/"Patchelf/Elf/SymbolLookup.olean"),
                            (here/"Eligibility.lean",here,oldlib/"Eligibility.olean")]:
        subprocess.run([other,*strict,"-R",root,"-o",output,src], cwd=w,
                       env=dict(os.environ, LEAN_PATH=str(oldlib)), check=True)
    run([lean,*strict,"-R",repo/"lean","-o",dest/"SymbolLookup.olean",raw])
    for mod in ["HashSupport", "QuerySupport", "Equivalence", "LibraryControls", "Eligibility", "Audit", "Run"]:
        run([lean,*strict,"-R",here,"-o",w/(mod+".olean"),here/(mod+".lean")])
    controls = here / "controls"
    dso = w / "libtwo.so"
    run(["cc","-fPIC","-shared","-nostdlib","-Wl,--build-id=none,--hash-style=both,-soname,libtwo.so",
         "-Wl,-rpath,$ORIGIN","-Wl,--version-script="+str(controls/"versions.map"),
         "-o",dso,controls/"exports.c"])
    got = subprocess.check_output([lean,*strict,"--run",here/"Run.lean",dso], cwd=w, env=env)
    assert got == (here / "queries.txt").read_bytes(), got
    print(got.decode(), end="")
