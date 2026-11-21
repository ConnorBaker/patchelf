"""Recompile the carried caller and both presentation proofs on the exact joint parent."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for key in ("lean", "out"):
    parser.add_argument("--" + key, type=Path, required=True)
for key in ("src", "lib"):
    parser.add_argument("--" + key, type=Path, action="append", required=True,
                        help="Joint source or compiled root, highest priority first")
args = parser.parse_args()
here = Path(__file__).resolve().parent
dst = args.out.resolve()
dst.mkdir()
top = dst / "carried"
old = dst / "baseline"
top.mkdir()
old.mkdir()
sdk = args.lean.resolve()
joint = json.load(gzip.open(here.parent / "results/manifest.json.gz"))["joint"]
delta = json.loads((here / "bindings.json").read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def find(n, suffix, roots):
    rel = Path(*n.split(".")).with_suffix(suffix)
    return next(root / rel for root in roots if (root / rel).is_file())

def build(n, source, destination, roots):
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [destination] + roots))}
    obj = destination / (n + ".olean")
    subprocess.run([sdk, "-DwarningAsError=true", "-R", source.parent, "-o", obj, source],
                   env=env, check=True)
    return obj

for n, row in joint.items():
    assert sha(find(n, ".olean", args.lib)) == row["olean"], n
done = set()
def compile_delta(n):
    if n not in delta or n in done:
        return
    for k in joint[n]["direct"]:
        compile_delta(k)
    src = find(n, ".lean", [here / "source"] + args.src)
    assert sha(src) == delta[n]["source"], n
    obj = build(n, src, top, args.lib)
    assert sha(obj) == delta[n]["olean"], n
    done.add(n)
for n in delta:
    compile_delta(n)
for target, sub, modules in [(old,"baseline",["OldCarrier","OldPublic"]),
                             (top,"comparison",["OriginalCarrier","CompareCarried","CarriedPublic"])]:
    for n in modules:
        build(n, here / sub / (n + ".lean"), target, args.lib)
    subprocess.run([sdk.parent / "leanchecker", modules[-1]], check=True,
                   env={**os.environ, "LEAN_PATH":os.pathsep.join(map(str,[target]+args.lib))})

from audit import audit
audit(sdk, here, args.src, [top] + args.lib)
