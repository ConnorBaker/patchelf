"""Materialize the changed proofs once and check them against the pinned production modules."""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
for name in ("sdk", "project", "out"):
    p.add_argument("--" + name, type=Path, required=True)
p.add_argument("--parent", type=Path, help="Optional verified c7e8e234 production lean/ ancestor directory")
a = p.parse_args()
packet = Path(__file__).resolve().parent
root = a.out.resolve()
root.mkdir(exist_ok=False, parents=True)
src, lib = root / "source", root / "imports"
src.mkdir()
lib.mkdir()
lean = str(a.sdk.resolve() / "bin/lean")
env = {**os.environ, "LEAN_PATH": str(lib)}
project = a.project.resolve()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def build(home, path, target, strict):
    target.parent.mkdir(parents=True, exist_ok=True)
    flags = ["-DwarningAsError=true", "-DmaxHeartbeats=200000"] if strict else []
    subprocess.run([lean, *flags, "-R", home, "-o", target, path], env=env, cwd=home, check=True)

prod = json.loads((packet / "production.json").read_text())["selected"]
for n, recipe in sorted(prod.items(), key=lambda entry: len(entry[1]["imports"])):
    rel = Path(*n.split(".")).with_suffix(".lean")
    f, out = project / rel, (lib / rel).with_suffix(".olean")
    assert sha(f) == recipe["source"], f
    if a.parent and not recipe["fresh"]:
        ancestor = a.parent.resolve()
        assert sha(ancestor / rel) == recipe["source"]
        old = (ancestor / ".lake/build/lib/lean" / rel).with_suffix(".olean")
        assert sha(old) == recipe["olean"]
        out.parent.mkdir(parents=True, exist_ok=True)
        for suffix, digest in recipe["facets"].items():
            oldfile, newfile = old.with_suffix(suffix), out.with_suffix(suffix)
            assert sha(oldfile) == digest
            shutil.copy2(oldfile, newfile)
    else:
        build(project, f, out, False)

order = ["GNUReach","SysVReach","Role","VersionQualification","RoleWitness","OrderedQuery",
         "CheckedWinners","QueryMain","RouteFields","SysVOrder","PageOrigin","MappedWord",
         "GNUOrder","ForeignCheck","PublicWinners"]
sources = json.loads((packet / "sources.json").read_text())
for n in order:
    recipe, f = sources[n], src / (n + ".lean")
    shutil.copy2(packet / (recipe.get("local") or recipe["baseline"]), f)
    if "diff" in recipe:
        assert sha(f) == recipe["base_sha256"]
        subprocess.run(["patch", "--silent", str(f), str(packet / recipe["diff"])], check=True)
    assert sha(f) == recipe["sha256"], f
    build(src, f, lib / (n + ".olean"), True)
    print(n, "PASS", flush=True)
