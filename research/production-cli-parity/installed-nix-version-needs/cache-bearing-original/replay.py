"""Replay using the pinned Lean SDK and an independently built f8/lower proof library."""
from argparse import ArgumentParser
from pathlib import Path
import gzip
import hashlib
import json
import os
import subprocess

parser = ArgumentParser(description=__doc__)
parser.add_argument("lean", type=Path)
parser.add_argument("library", type=Path)
parser.add_argument("work", type=Path)
parser.add_argument("sources", nargs="*", type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
index = json.loads(gzip.decompress((here / "closure.json.gz").read_bytes()))
work = args.work.resolve()
work.mkdir(parents=True, exist_ok=False)
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[work,args.library.resolve()])))
seen = set()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def build(name):
    if name in seen:
        return
    info = index[name]
    for dep in info["direct"]:
        build(dep)
    if info["category"] == "new":
        src = here / (name + ".lean")
        assert sha(src) == info["sourceSha"], name
        subprocess.run([args.lean.resolve(),"-DwarningAsError=true","-o",work/(name+".olean"),src.name],
                       cwd=here,env=env,check=True)
    else:
        obj = args.library.joinpath(*name.split(".")).with_suffix(".olean")
        assert sha(obj) == info["facets"][".olean"], name
    seen.add(name)

for root in ("PhysicalOwners","OwnedDispatch","ProjectedImage","DropOriginal"):
    build(root)
if args.sources:
    subprocess.run([args.lean.resolve(),"-DwarningAsError=true","--run","Certified.lean",
                    *(p.resolve() for p in args.sources)], cwd=here,env=env,check=True)
