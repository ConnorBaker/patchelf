"""Replay the changed version-proof cone on the verified joined-license inputs."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for key in ("base", "two-modes", "note-geometry", "joined-license", "sdk", "work"):
    p.add_argument("--" + key, type=Path, required=True)
a = p.parse_args()
packet = Path(__file__).resolve().parent
sdk, work = a.sdk.resolve(), a.work.resolve()
work.mkdir(parents=True, exist_ok=False)
overlays = [a.joined_license.resolve(), a.note_geometry.resolve(), a.two_modes.resolve()]
sources = [*overlays, a.base.resolve() / "src"]
objects = [*overlays, a.base.resolve() / "lib"]
ledger = json.loads(gzip.decompress((packet / "ledger.json.gz").read_bytes()))
changed = set(json.loads((packet / "verification.json").read_text())["reverse"])
env = dict(os.environ, PATH=str(sdk / "bin") + ":" + os.environ["PATH"],
           LEAN_PATH=":".join(map(str, [work, *objects])))

def locate(roots, name, suffix):
    path = Path(*name.split(".")).with_suffix(suffix)
    return next(root / path for root in roots if (root / path).is_file())

def check(file, digest):
    if hashlib.sha256(file.read_bytes()).hexdigest() != digest:
        raise ValueError(f"unexpected bytes for {file}")

for n, row in ledger.items():
    if n not in changed:
        check(locate(sources, n, ".lean"), row["source"])
        check(locate(objects, n, ".olean"), row["olean"])
    elif n == "ImportTotal":
        shutil.copyfile(packet / "ImportTotal.lean", work / "ImportTotal.lean")
    else:
        shutil.copyfile(locate(sources, n, ".lean"), work / (n + ".lean"))
subprocess.run(["patch", "-s", "-i", packet / "selected.patch"], cwd=work, check=True)
waiting = set(changed)
while waiting:
    n = next(n for n in sorted(waiting) if not waiting.intersection(ledger[n]["direct"]))
    src = work / (n + ".lean")
    check(src, ledger[n]["source"])
    for dep, digest in ledger[n]["direct"].items():
        check(locate([work, *objects], dep, ".olean"), digest)
    subprocess.run([sdk / "bin/lean", "-DwarningAsError=true", "-o", n + ".olean", src.name],
                   cwd=work, env=env, check=True)
    check(src.with_suffix(".olean"), ledger[n]["olean"])
    waiting.remove(n)
for n in ("ImportTotal", "VersionEnrollment", "CacheModeUseful", "CacheModeWitness"):
    subprocess.run([sdk / "bin/leanchecker", n], cwd=work, env=env, check=True)
print(f"Verified {len(changed)} rebuilt modules and {len(ledger)} source/artifact pairs.")
