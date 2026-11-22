"""Rebind the object law on a verified 6031 product and compare the actual public ADD on the watch DSO."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
RESEARCH = next(p for p in HERE.parents if p.name == "research")
OBJECTS = next(RESEARCH.glob("**/original-dispatch/nonempty-object/ObjectAcquisition.lean")).parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
OBJECT_LEAVES = ["ObjectFrames", "ObjectOriginal", "ObjectAcquisition"]
REBOUND = ["Accepted", "Prepare", "Compact", "FileResult"]
DRIVERS = {"Actual": "actual", "Watch": "watch", "RealObject": "objects"}

def replay(product, public, sdk, kernel):
    receipt = json.loads((HERE/"receipt.json").read_text())
    assert sha(sdk/"lean") == receipt["lean"]
    graph = json.load(gzip.open(PARENT/"bindings.json.gz"))["graph"]
    for key, row in graph.items():
        tier = product if key.startswith(("Patchelf.", "Cli.")) else public
        path = tier.joinpath(*key.split("."))
        for suffix, digest in {".lean": row["source"], **row["facets"]}.items():
            assert sha(path.with_suffix(suffix)) == digest, (key, suffix)
    fixture = runpy.run_path(str(PARENT/"replay.py"))
    with tempfile.TemporaryDirectory(prefix="patchelf-watch-law-") as name:
        w = Path(name)
        env = os.environ | {"PATH": str(sdk) + os.pathsep + os.environ["PATH"],
                            "LEAN_PATH": os.pathsep.join(map(str, [w, public, product]))}
        def run(*args):
            return subprocess.run(args, cwd=w, env=env, text=True, check=True, stdout=subprocess.PIPE).stdout
        def build(key):
            run(sdk/"lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000", "-o", key+".olean", key+".lean")
        for key in OBJECT_LEAVES:
            shutil.copyfile(OBJECTS/(key+".lean"), w/(key+".lean"))
        for key in REBOUND:
            shutil.copyfile(public/(key+".lean"), w/(key+".lean"))
        for patch in ["objects.patch", "accepted.patch"]:
            run("patch", "-s", "-p1", "-i", HERE/patch)
        for key in OBJECT_LEAVES + REBOUND:
            assert sha(w/(key+".lean")) == receipt["upper"][key]["source"], key
            build(key)
            assert sha(w/(key+".olean")) == receipt["upper"][key]["olean"], key
        if kernel:
            run(sdk/"leanchecker", "--fresh", "FileResult")
        for key in ["Selected", "Acquire"]:
            shutil.copyfile(PARENT/(key+".lean"), w/(key+".lean"))
            build(key)
        sources = {f"{kind}-{bool(entry)}-{hide}": src
                   for kind, entry, hide, src in fixture["PARENT"]["sources"](w)}
        fixture["extra"](w, sources)
        named = w/"inputs"
        named.mkdir()
        for key, digest in receipt["inputs"].items():
            assert sha(sources[key]) == digest, key
            os.link(sources[key], named/key)
            sources[key] = named/key
        for key, kind in DRIVERS.items():
            flags = receipt["cases"][kind]
            argv = ([w/"normal.out"] if key == "Actual" else []) + [sources[k] for k in flags]
            output = run(sdk/"lean", "-DwarningAsError=true", "--run", HERE/(key+".lean"), *argv)
            assert output == (HERE/(kind+".txt")).read_text(), (key, output)
            print(output, end="")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ["product", "public", "sdk"]:
        parser.add_argument(key, type=lambda s: Path(s).resolve())
    parser.add_argument("--skip-kernel", action="store_true")
    args = parser.parse_args()
    replay(args.product, args.public, args.sdk, not args.skip_kernel)
