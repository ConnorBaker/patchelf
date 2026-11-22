"""Recheck incumbent rejection on the reached two-offer ADD."""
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
P = HERE.parent
base = runpy.run_path(str(P / "nonempty-object/replay.py"))
fixture = runpy.run_path(str(P / "replay.py"))
parser = argparse.ArgumentParser(description=__doc__)
for name in ("product", "public", "sdk"):
    parser.add_argument(name, type=lambda x: Path(x).resolve())
args = parser.parse_args()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
graph = json.load(gzip.open(P / "bindings.json.gz"))["graph"]
for name, row in graph.items():
    parent = args.product if name.startswith(("Patchelf.", "Cli.")) else args.public
    path = parent.joinpath(*name.split("."))
    for suffix, digest in {".lean": row["source"], **row["facets"]}.items():
        assert sha(path.with_suffix(suffix)) == digest, (name, suffix)
assert sha(args.sdk / "lean") == json.loads((P / "nonempty-object/receipt.json").read_text())["lean"]
rows = json.loads((HERE / "bindings.json").read_text())["new"]
with tempfile.TemporaryDirectory(prefix="patchelf-first-offer-") as t:
    w = Path(t)
    env = os.environ | {"PATH": str(args.sdk) + os.pathsep + os.environ["PATH"],
                        "LEAN_PATH": os.pathsep.join(map(str, [w, args.public, args.product]))}
    def run(*argv):
        return subprocess.run(argv, cwd=w, env=env, stdout=subprocess.PIPE, check=True, text=True).stdout
    for name in base["OBJECT_LEAVES"]:
        shutil.copyfile(base["OBJECTS"] / (name+".lean"), w / (name+".lean"))
    shutil.copyfile(args.public / "Accepted.lean", w / "Accepted.lean")
    for patch in ("objects.patch", "accepted.patch"):
        run("patch", "-s", "-p1", "-i", P / "nonempty-object" / patch)
    for n, row in rows.items():
        f = w / (n + ".lean")
        if not f.exists():
            shutil.copyfile(HERE / f.name, f)
        assert sha(f) == row["source"], n
        run(args.sdk / "lean", "-DwarningAsError=true", "-o", n+".olean", f.name)
        assert sha(f.with_suffix(".olean")) == row["facets"][".olean"], n
    run(args.sdk / "leanchecker", "--fresh", "FirstOffer")
    src = {f"{k}-{bool(e)}-{h}": f for k,e,h,f in fixture["PARENT"]["sources"](w)}
    fixture["extra"](w,src)
    keys = ("path-True-False", "at672", "path-True-True", "equalneighbor")
    result = run(args.sdk / "lean", "-DwarningAsError=true", "--run", HERE / "FirstCase.lean", *(src[k] for k in keys))
    assert result == (HERE / "FirstCase.txt").read_text()
    print(result, end="")
