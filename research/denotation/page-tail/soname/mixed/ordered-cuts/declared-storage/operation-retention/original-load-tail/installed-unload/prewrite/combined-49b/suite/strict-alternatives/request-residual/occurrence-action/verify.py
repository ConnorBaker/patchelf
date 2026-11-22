"""Rebuild the changed Main cone on the pinned a98 interfaces and replay the two callers."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

packet = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for flag in ["repo", "flat", "sdk"]:
    parser.add_argument("--" + flag, type=Path, required=True)
parser.add_argument("--trace", action="store_true")
args = parser.parse_args()
repo, flat, sdk = (a.resolve() for a in [args.repo, args.flat, args.sdk])
receipt = json.loads(gzip.decompress((packet / "results.json.gz").read_bytes()))
combined = next(repo.glob("research/denotation/**/defined-pool/combined-publication/bindings.json"))
roster_file = combined.parent.parent / "original-resources/inputs.json.gz"
sha = lambda data: hashlib.sha256(data).hexdigest()
assert sha(roster_file.read_bytes()) == receipt["priorRoster"]
assert sha((sdk / "lean").read_bytes()) == receipt["sdk"]
roster = json.loads(gzip.decompress(roster_file.read_bytes()))["modules"]
updates = json.loads(combined.read_text())["changed"]
modules = ["Patchelf/CLI/PathSharing", "Patchelf/CLI/PathRows", "Patchelf/CLI/PathOccurrences",
           "Patchelf/CLI/Flags", "Patchelf/Main"]

def original(path):
    return subprocess.check_output(["git", "-C", repo, "show", receipt["parent"] + ":" + path])

with tempfile.TemporaryDirectory(prefix="path-occurrence-replay-") as temp:
    work = Path(temp)
    new = work / "new"
    for name, row in roster.items():
        stem = name.replace(".", "/")
        record = updates.get(name, row)
        if name.startswith("Patchelf"):
            assert sha(original("lean/" + stem + ".lean")) == record["source"]
        for suffix, digest in record["facets"].items():
            src = flat / (stem + suffix)
            assert sha(src.read_bytes()) == digest
            if stem not in modules:
                dest = new / (stem + suffix)
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.symlink_to(src)
    (work / "base").symlink_to(flat)
    for stem in modules:
        dest = new / (stem + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(original("lean/" + stem + ".lean"))
    (work / "version").write_bytes(original("version"))
    subprocess.run(["patch", "-p2", "-i", packet / "action.patch"], cwd=new, check=True)
    env = dict(os.environ, LEAN_PATH=str(new) + ":" + str(work),
               PATH=str(sdk) + ":" + os.environ["PATH"], PYTHONDONTWRITEBYTECODE="1")
    def run(argv, cwd=work):
        subprocess.run(argv, cwd=cwd, env=env, check=True)
    for m in modules:
        run([sdk / "lean", "-DwarningAsError=true", "-o", m + ".olean", m + ".lean"], new)
    for k, digest in receipt["candidateFacets"].items():
        assert sha((new / k).read_bytes()) == digest, k
    for m in ["Old", "OriginalGoal", "Equivalent", "CountedLaw", "GoalLaw", "Positions"]:
        src = packet / (m + ".lean")
        if m in receipt["originalSources"]:
            assert sha(src.read_bytes()) == receipt["originalSources"][m]
        shutil.copyfile(src, work / src.name)
        run([sdk / "lean", "-DwarningAsError=true", "-o", m + ".olean", m + ".lean"])
    # The comparison definitions are the four original function bodies with renamed declarations.
    import re
    for module, name, source in [
        ("Old", "editPathRows", "PathRows"), ("Old", "roleGoal", "PathOccurrences"),
        ("OriginalGoal", "goal", "PathOccurrences"), ("OriginalGoal", "checkCounted", "PathOccurrences")
    ]:
        prior = original("lean/Patchelf/CLI/" + source + ".lean").decode()
        first = prior.index("def " + name + " ")
        following = re.search(r"\n(?=def |/--|end )", prior[first:])
        body = prior[first:first+following.start()].rstrip()
        renamed = {"editPathRows": "originaleditPathRows", "roleGoal": "originalroleGoal",
                   "goal": "originalGoal", "checkCounted": "originalCheckCounted"}[name]
        body = body.replace("def " + name + " ", "def " + renamed + " ", 1)
        if module == "OriginalGoal":
            body = body.replace("roleGoal", "originalroleGoal")
        assert body in (work / (module + ".lean")).read_text()
    # Re-elaborate the two downstream semantic statements with their historical proof bodies.
    typed = next(repo.glob("research/denotation/**/from-original/typed/EditRows.lean")).parent
    shutil.copyfile(typed / "DynamicValidity.lean", work / "DynamicValidity.lean")
    rows = (typed / "EditRows.lean").read_text().replace("import CutRows",
        "import DynamicValidity\nimport Patchelf.CLI.PathRows").replace(
        "open Patchelf Elf OriginalField CLI ClassView", "open Patchelf Elf CLI ClassView").replace(
        "unfold editPathRows at done", "unfold editPathRows changedSecondary at done")
    (work / "EditRows.lean").write_text(rows)
    old_set = (repo / "research/lean-api-audits/ordered-path-set/PathSet.lean").read_text()
    adapted = old_set.replace("import Patchelf.CLI.PathOccurrences",
        "import Patchelf.CLI.PathOccurrences\nimport Equivalent").replace(
        "force written false := rfl", "force written false := PathOccurrences.role_same ..")
    (work / "PathSet.lean").write_text(adapted)
    for m in ["DynamicValidity", "EditRows", "PathSet"]:
        run([sdk / "lean", "-DwarningAsError=true", "-o", m + ".olean", m + ".lean"])
    run([sdk / "leanchecker", "--fresh", "GoalLaw"])
    run([sdk / "leanchecker", "--fresh", "Positions"])
    (work / "Run.lean").write_text("import Patchelf.Main\n")
    for key in ["base", "new"]:
        exe = work / (key + "-run")
        exe.write_text("#!/bin/sh\nexec env " + shlex.quote("LEAN_PATH=" + str(work / key)) +
                       " " + shlex.join([str(sdk / "lean"), "--run", str(work / "Run.lean")]) + ' "$@"\n')
        exe.chmod(0o700)
        run([sys.executable, packet / "matrix.py", packet.parent, key, sdk])
        run([sys.executable, packet / "hazards.py", packet.parent, key])
        for suffix, expected in [("results", "checks"), ("hazards", "hazards")]:
            assert json.loads((work / (key+"."+suffix+".json")).read_text()) == receipt[expected]
        source = gzip.decompress((packet.parents[2] / "60-cli-path-occurrences.elf.gz").read_bytes())
        (work / "case60").write_bytes(source)
        subprocess.run([sdk / "lean", "--run", packet / "Exposed.lean", work / "case60"],
                       env=dict(env, LEAN_PATH=str(work/key)), check=True)
    if args.trace:
        alias = bytearray(source)
        alias[65016:65024] = (126).to_bytes(8, "little")
        (work / "alias").write_bytes(alias)
        run([sys.executable, packet / "trace.py", packet.parent, repo, sdk])
