"""Rebuild the checked source-reverse from the two-mode and note-geometry replays."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for flag in ("base", "two-modes", "note-geometry", "sdk", "work"):
    p.add_argument("--" + flag, required=True, type=Path)
a = p.parse_args()
base, two, previous, sdk, work = (x.resolve() for x in vars(a).values())
here = Path(__file__).resolve().parent

work.mkdir(parents=True, exist_ok=False)
comparison = work / "comparison"
comparison.mkdir()
parents = [previous, two, base / "lib"]
source_dirs = [previous, two, base / "src"]
pins = json.loads((here / "bindings.json").read_text())
roster = json.load(gzip.open(here.parent / "closure.json.gz"))
previous_pins = json.loads((here.parent / "note-geometry" / "bindings.json").read_text())
comparisons = {"LicensedNotes":"NoteThroughFitting","SmallerSuffix":"ValidatedSuffix","ExactProducer":"CacheModePlan","ExactCarry":"CacheModeCommand"}

def find(roots, module, ext):
    stem = Path(*module.split(".")).with_suffix(ext)
    return next(r / stem for r in roots if (r / stem).is_file())

def check(file, sha):
    if hashlib.sha256(file.read_bytes()).hexdigest() != sha:
        raise ValueError(f"binding changed: {file}")

def reap(module, roots):
    d = pins[module]
    root = roots[0]
    src = root / (module + ".lean")
    check(src, d["source"])
    env = dict(os.environ, LEAN_PATH=":".join(map(str, roots)), PATH=str(sdk/"bin")+":"+os.environ["PATH"])
    actual = {}
    for entry in subprocess.check_output([sdk/"bin/lean", "--deps", src], cwd=root, env=env, text=True).splitlines():
        f = Path(entry)
        if f.is_relative_to(sdk):
            name = "sdk:"+str(f.relative_to(sdk))
        else:
            parent = next(r for r in roots if f.is_relative_to(r))
            name = ".".join(f.relative_to(parent).with_suffix("").parts)
        actual[name] = hashlib.sha256(f.read_bytes()).hexdigest()
    if actual != d["direct"]:
        raise ValueError(f"wrong imports for {module}")
    subprocess.run([sdk/"bin/lean","-DwarningAsError=true","-o",module+".olean",src.name],cwd=root,env=env,check=True)
    check(src.with_suffix(".olean"), d["olean"])
    return env

for n, r in roster.items():
    g = previous_pins.get(n)
    check(find(parents,n,".olean"), g["olean"] if g else r["olean"])
    check(find(source_dirs,n,".lean"), g["source"] if g else r["sha"])

affected = set(pins) - set(comparisons) - {"LicenseCases"}
for n in affected:
    shutil.copyfile(find(source_dirs,n,".lean"),work/(n+".lean"))
subprocess.run(["patch","-s","-i",str(here/"selected.patch")],cwd=work,check=True)
while affected:
    n = next(n for n in sorted(affected) if not affected.intersection(pins[n]["direct"]))
    live = reap(n,[work,*parents])
    affected.remove(n)
for n in ("CacheModeUseful","CacheModeWitness"):
    subprocess.run([sdk/"bin/leanchecker",n],cwd=work,env=live,check=True)

for n, k in comparisons.items():
    shutil.copyfile(work/(k+".lean"),comparison/(n+".lean"))
subprocess.run(["patch","-s","-i",str(here/"comparison.patch")],cwd=comparison,check=True)
shutil.copyfile(here/"LicenseCases.lean",comparison/"LicenseCases.lean")
for n in [*comparisons,"LicenseCases"]:
    old = reap(n,[comparison,*parents])
subprocess.run([sdk/"bin/leanchecker","ExactCarry"],cwd=comparison,env=old,check=True)
