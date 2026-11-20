"""Reopen the pinned source closure or check a previously compiled library module by module."""
import argparse
import functools
import gzip
import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path
q = argparse.ArgumentParser(description=__doc__)
q.add_argument("--sdk", type=Path, required=True)
q.add_argument("--repo", type=Path, required=True)
q.add_argument("--out", type=Path, required=True)
q.add_argument("--graph", choices=["b533", "f918"], required=True)
q.add_argument("--verified", type=Path)
q.add_argument("--case", action="append", nargs=3, metavar=("CACHED_ORIGINAL", "REQUEST_FILE", "EXPECTED_OUTPUT"))
a = q.parse_args()
sdk, repo, base = a.sdk.resolve(), a.repo.resolve(), a.out.resolve()
here = Path(__file__).resolve().parent
product = "70db4de81f1ef672719a91f114f2e53281012eb6"
base.mkdir(exist_ok=False)
src, lib = base / "lean", base / "lib"
src.mkdir()
lib.mkdir()
(base / "version").write_bytes(subprocess.check_output(["git", "show", product + ":version"], cwd=repo))
g = json.loads(gzip.decompress((here/"catalogue.json.gz").read_bytes()))[a.graph]
bodies = json.loads(gzip.decompress((here/"sources.json.gz").read_bytes()))
env = {**os.environ, "LEAN_PATH": str(lib), "PATH": str(sdk/"bin")+":"+os.environ["PATH"]}
@functools.lru_cache(None)
def sha(f):
    with f.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()
def lean(args, capture=False):
    return subprocess.run(["lean", *args], cwd=src, env=env, check=True, capture_output=capture, text=True)
for n, r in g["modules"].items():
    rel = Path(*n.split(".")).with_suffix(".lean")
    file, dest = src/rel, (lib/rel).with_suffix(".olean")
    file.parent.mkdir(exist_ok=True, parents=True)
    dest.parent.mkdir(exist_ok=True, parents=True)
    site = r["site"]
    if site and site.startswith("git:"):
        file.write_bytes(subprocess.check_output(["git", "show", product+":"+site[4:]], cwd=repo))
    elif site:
        file.write_bytes((here/site).read_bytes())
    else:
        file.write_text(bodies[r["source"]])
    assert sha(file) == r["source"], n
    actual = {}
    for raw in lean(["--deps", rel], True).stdout.splitlines():
        p = Path(raw)
        key = "project/"+str(p.relative_to(lib)) if p.is_relative_to(lib) else "sdk/"+str(p.relative_to(sdk))
        actual[key] = sha(p)
    assert actual == r["imports"], n
    if a.verified:
        for suffix in r["facets"]:
            donor = (a.verified.resolve()/rel).with_suffix(suffix)
            if n in g["roots"]:
                shutil.copyfile(donor, dest.with_suffix(suffix))
            else:
                dest.with_suffix(suffix).symlink_to(donor)
    else:
        lean(["-DwarningAsError=true", "-o", dest, rel])
    assert all(sha(dest.with_suffix(k)) == v for k,v in r["facets"].items()), n
subprocess.run(["leanchecker", *g["roots"]], cwd=lib, env=env, check=True)
for paths in a.case or []:
    case = [str(Path(x).resolve()) for x in paths]
    lean(["--run", ("SharedCase.lean" if a.graph == "b533" else "OriginalCommandCase.lean"), *case])
print(f'{a.graph}: {len(g["modules"])} source/import bindings verified')
