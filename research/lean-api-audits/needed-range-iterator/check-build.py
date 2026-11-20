"""Check a source-reverse build of the finite-range iterator relative to its built parent."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import re
import subprocess

arg = argparse.ArgumentParser(description=__doc__)
for key in ("parent", "successor", "build-log"):
    arg.add_argument("--" + key, type=Path, required=True)
a = arg.parse_args()
old, new = a.parent.resolve(), a.successor.resolve()
def git(cwd, *cmd):
    return subprocess.check_output(["git", "-C", cwd.parent, *cmd])
@cache
def digest(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()
def inventory(root):
    state = {}
    for path in (root/".lake/build/ir").rglob("*.setup.json"):
        record = json.loads(path.read_text())
        name = record["name"]
        if name.startswith("Patchelf"):
            state[name] = record["importArts"]
    return state
assert git(old, "rev-parse", "HEAD").strip() == git(new, "rev-parse", "HEAD^").strip()
seed = "Patchelf.Elf.StoredNeeded"
assert git(new, "diff", "--name-only", "HEAD^", "HEAD", "--", "lean").decode().splitlines() == [
    "lean/Patchelf/Elf/StoredNeeded.lean"]
report = {}
for stage, root in (("parent", old), ("successor", new)):
    sources = git(root, "ls-tree", "-r", "--name-only", "HEAD", "lean").decode().splitlines()
    counted = []
    for src in sources:
        file = root.parent/src
        if src.endswith((".lean", ".c", "/lake-manifest.json", "/lean-toolchain")):
            content = file.read_bytes()
            assert content == git(root, "show", f"HEAD:{src}"), src
            if src.endswith(".lean"):
                counted.extend(content.splitlines())
    report[stage] = {"physical": len(counted), "nonblank": sum(bool(l.strip()) for l in counted)}
base, after = inventory(old), inventory(new)
reverse = {name for name, deps in after.items() if seed in deps or name == seed}
built = {match[1] for match in re.finditer(r"Built (Patchelf(?:\.\w+)*) \(", a.build_log.read_text())}
assert reverse <= built and "Build completed successfully" in a.build_log.read_text()
for stage, root, mods in (("parent", old, base), ("successor", new, after)):
    total = 0
    for caller, deps in mods.items():
        for name, paths in deps.items():
            lib = root/(".lake/packages/Cli/.lake/build/lib/lean" if name.startswith("Cli.")
                         else ".lake/build/lib/lean")
            for captured in map(Path, paths):
                current = lib.joinpath(*name.split(".")[:-1], captured.name)
                assert digest(captured) == digest(current), (caller, name)
                if stage == "successor" and caller in reverse:
                    assert current == captured, (caller, name)
                total += 1
    report[stage].update(modules=len(mods), compilation_bindings=total,
                         executable=digest(root/".lake/build/bin/patchelf"))
report.update(source_reverse=sorted(reverse), extra_auxiliary_modules=sorted(set(after)-set(base)))
print(json.dumps(report, indent=2))
