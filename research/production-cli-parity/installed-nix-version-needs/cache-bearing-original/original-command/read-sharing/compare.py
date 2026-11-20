"""Compile the changed public cone and verify the frozen f213 continuations."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for key in ("sources", "baseline", "sdk", "work"):
    p.add_argument("--" + key, required=True, type=Path)
args = p.parse_args()
src, base, sdk, work = [v.resolve() for v in vars(args).values()]
work.mkdir(parents=True, exist_ok=False)
here = Path(__file__).resolve().parent
records = json.loads(gzip.decompress((here.parent / "closure.json.gz").read_bytes()))
env = dict(os.environ, LEAN_PATH=f"{work}:{base}", PATH=f"{sdk}/bin:" + os.environ["PATH"])
def source(name):
    return (src / (name + ".lean")).read_text()
def write(name, text):
    (work / (name + ".lean")).write_text(text)
def digest(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

pins = json.loads((here / "successor.json").read_text())
def compile_module(name):
    pin = pins.get(name)
    if pin:
        if digest(work / (name + ".lean")) != pin["source"]:
            raise ValueError(f"{name} source differs")
        for dep, expected in pin["direct"].items():
            part = Path(*dep.split(".")).with_suffix(".olean")
            file = work / part if (work / part).is_file() else base / part
            if digest(file) != expected:
                raise ValueError(f"{name} import {dep} differs")
    subprocess.run([sdk / "bin/lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
                   cwd=work, env=env, check=True)
    if pin and digest(work / (name + ".olean")) != pin["olean"]:
        raise ValueError(f"{name} artifact differs")

# Only compile newly selected modules or old modules with a transitive source change.
deps = {n: set(r["direct"]) for n, r in records.items()}
changed = {f.stem for f in (here / "src").glob("*.lean")}
for n in changed:
    shutil.copyfile(here / "src" / (n + ".lean"), work / (n + ".lean"))
    imports = re.findall(r"^import (\w+)$", (work / (n + ".lean")).read_text(), re.M)
    deps[n] = set(imports)
done = set()
dirty = set(changed)
while (parents := dirty | {n for n in deps if deps[n] & dirty}) != dirty:
    dirty = parents
def visit(n):
    if n in done:
        return
    for dep in sorted(deps[n]):
        visit(dep)
    if n in dirty:
        if n not in changed:
            write(n, source(n))
        compile_module(n)
    done.add(n)
visit("OriginalResourceCase")

# Rename only the former declarations so both semantics can be used in one kernel.
old = source("RelocationOwner")
start, end = old.index("def observed ("), old.index("end Patchelf.")
write("OldReloc", "import RelocationOwner\n" + old[old.index("open Patchelf "):old.index("def program (")]
      + old[start:end].replace("def observed (", "def observedOriginal (")
      + "end Patchelf.Elf.ResolutionCache.Phases.Relocations\n")
for n, parent, names in (
    ("FittingRelocations", "OldReloc", ["Relocations.observed", "fittingRelocations"]),
    ("FittingFromInput", "OldFittingRelocations", ["fittingRelocations", "stageFrom", "actionSource"]),
    ("PlannedOutput", "OldFittingFromInput", ["actionSource", "plannedOutput", "takeResult"]),
):
    old = source(n)
    for name in names:
        old = re.sub(re.escape(name) + r"(?![A-Za-z])", name + "Original", old)
    write("Old" + n, "import " + parent + "\n" + old)
old = source("PairPublication").replace("def withPair (", "def withPairOriginal (")
old = old.replace("Relocations.observed ", "Relocations.observedOriginal ").replace("import RelocationOwner", "import OldReloc")
old = old.replace("#print axioms CacheFitImage.withPair", "#print axioms CacheFitImage.withPairOriginal")
old = old.replace("← plannedOutput ", "← plannedOutputOriginal ").replace(":= plannedOutput ", ":= plannedOutputOriginal ")
write("OldPair", "import OldPlannedOutput\n" + old)
write("SourceModePair", source("SourceModePair"))
for f in (here / "comparison").glob("*.lean"):
    shutil.copyfile(f, work / f.name)
for n in ("OldReloc", "OldFittingRelocations", "OldFittingFromInput", "OldPlannedOutput", "OldPair",
          "SourceModePair", "RelocEquality", "StageEq", "ModeEq", "ExactCommand", "ReaderControls"):
    compile_module(n)
# Bring the actual specialized experiment and selected higher-order caller into one kernel.
body = subprocess.run(["patch", "-s", "-o", "-", str(work / "PairPublication.lean"),
                       str(here / "comparison/specialized.patch")], capture_output=True, text=True, check=True).stdout
law = "theorem specialized_eq (src text dest file) : specialized src text dest file = qualifyCommand src text dest file := rfl"
write("SpecializedWitness", "import OriginalResourceCommand\n" +
      body.replace("qualifyCommand", "specialized").replace("end CacheFitImage", law + "\nend CacheFitImage"))
compile_module("SpecializedWitness")
for n in ("OriginalResourceCommand", "ExactCommand", "SpecializedWitness"):
    subprocess.run([sdk / "bin/leanchecker", n], cwd=work, env=env, check=True)
print(f"Verified {len(done)}-module case cone, {len(done & dirty)} changed or source-dependent modules.")
