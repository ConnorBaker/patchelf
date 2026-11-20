"""Apply the two-line reduction and check its exact public equality."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for key in ("original", "base", "work", "sdk"):
    p.add_argument("--" + key, type=Path, required=True)
args = p.parse_args()
old, base, work, sdk = (v.resolve() for v in vars(args).values())
here = Path(__file__).resolve().parent
work.mkdir(parents=True, exist_ok=False)
names = ["CacheModePair", "CacheModeCommand", "CacheModeQualified", "CacheModeUseful", "CacheModeWitness"]
for name in names:
    shutil.copyfile(old / (name + ".lean"), work / (name + ".lean"))
subprocess.run(["patch", "-s", "-i", str(here / "candidate.patch")], cwd=work, check=True)
pins = json.loads((here / "bindings.json").read_text())

def check(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"unexpected content: {path}")

def compile(name, imports):
    f = name + ".lean"
    check(work / f, pins[name]["source"])
    env = dict(os.environ, LEAN_PATH=":".join(map(str, imports)), PATH=str(sdk / "bin") + ":" + os.environ["PATH"])
    subprocess.run([sdk / "bin/lean", "-DwarningAsError=true", "-o", name + ".olean", f], cwd=work, env=env, check=True)
    check(work / (name + ".olean"), pins[name]["olean"])
    return env

for name in names:
    env = compile(name, [work, old, base / "lib"])
subprocess.run([sdk / "bin/leanchecker", "CacheModeUseful"], cwd=work, env=env, check=True)

def body(module, start):
    s = (work / (module + ".lean")).read_text()
    return s[s.index(start):s.index("end CacheFitImage.TwoMode")]

# Put just the changed actual definitions into the prior graph under new names.
read = body("CacheModePair", "def sourceModePairAt").replace("def sourceModePairAt", "def actualNotePair")
outer = body("CacheModeCommand", "def withPair").replace("withPair", "actualNoteContinuation")
outer = outer.replace("qualifyCommand", "actualNoteQualifier").replace("sourceModePairAt", "actualNotePair")
(work / "ExactGeometry.lean").write_text((here / "imports.lean.inc").read_text() + read + outer +
                                         (here / "proof.lean.inc").read_text())
env = compile("ExactGeometry", [old, base / "lib"])
env["LEAN_PATH"] = str(work / "comparison") + ":" + env["LEAN_PATH"]
(work / "comparison").mkdir()
shutil.copyfile(work / "ExactGeometry.olean", work / "comparison/ExactGeometry.olean")
subprocess.run([sdk / "bin/leanchecker", "ExactGeometry"], cwd=work / "comparison", env=env, check=True)
