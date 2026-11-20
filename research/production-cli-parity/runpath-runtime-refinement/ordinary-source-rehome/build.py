"""Reconstruct a public root, verifying sources and reusing only a transitive source-identical parent."""
import argparse
import gzip
import io
import tarfile
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

p = argparse.ArgumentParser(description=__doc__)
for param in ("repo", "out", "lake", "mathlib", "parent-imports"):
    p.add_argument("--"+param, type=Path, required=param in ("repo","out"))
p.add_argument("--root", action="append")
p.add_argument("--prepare-only", action="store_true")
args=p.parse_args()
here=Path(__file__).resolve().parent
repo=args.repo.resolve()
target=args.out.resolve()
target.mkdir(parents=True,exist_ok=False)
src=target/"source"
obj=target/"imports"
src.mkdir()
obj.mkdir()
def load(name):
    return json.loads(gzip.decompress((here/name).read_bytes()))
def sha(data):
    return hashlib.sha256(data).hexdigest()
roster=load("sources.json.gz")
changes=load("changes.json.gz")
base=repo/"research/dynamic-path-window/insertion/placement/comparison/package-version-sequence"
origin = json.loads(gzip.decompress((base/"sources.json.gz").read_bytes()))
supplement = json.loads(gzip.decompress((base/"source-support.json.gz").read_bytes()))
blobs = load("parent-blobs.json.gz")
archives = {}
def original(n):
    e=origin["modules"][n]
    if "path" in e:
        q=e["path"]
        path=base/q[6:] if q.startswith("local/") else repo/q
        if path.is_file() and sha(path.read_bytes())==e["source"]:
            return path.read_bytes()
        return subprocess.check_output(["git","cat-file","blob",blobs[n]],cwd=repo)
    if "archive" in e:
        archive=e["archive"]
        if archive not in archives:
            raw=subprocess.check_output(["git","show",origin["archive_commit"]+":"+archive],cwd=repo)
            archives[archive]=tarfile.open(fileobj=io.BytesIO(raw),mode="r:*")
        return archives[archive].extractfile(e["member"]).read()
    return supplement[n].encode()
selected={}
def prepare(n):
    if n in selected:
        return
    row=roster[n]
    for dep in row["deps"]:
        prepare(dep)
    file=src/(n+".lean")
    if (here/file.name).is_file():
        data=(here/file.name).read_bytes()
    elif n in changes:
        data=changes[n].encode()
    else:
        data=original(n)
    if sha(data)!=row["source"]:
        raise ValueError("source identity mismatch for "+n)
    file.write_bytes(data)
    old=args.parent_imports/(n+".olean") if args.parent_imports else None
    keep=bool(old and old.exists() and row.get("parent_artifact") and all(selected[d] for d in row["deps"])
              and row["source"]==row["parent_source"] and sha(old.read_bytes())==row["parent_artifact"])
    selected[n]=keep
    product=obj/(n+".olean")
    if keep:
        product.symlink_to(old.resolve())
    elif not args.prepare_only:
        if not args.lake or not args.mathlib:
            p.error("compilation requires --lake and --mathlib")
        subprocess.run([args.lake.resolve(),"env","lean","-DwarningAsError=true","-DmaxHeartbeats=200000",
                        "-R",src,"-o",product,file],cwd=args.mathlib.resolve(),
                       env=dict(os.environ,LEAN_PATH=str(obj)),check=True)
for root in args.root or [n for n in ("PolicyPackageMain","PolicyPackageReady","OrdinaryEmptyGNUWatchMain","PlacedWatch") if n in roster]:
    prepare(root)
print(json.dumps(dict(selected=len(selected),reused=sum(selected.values()),sources=str(src),imports=str(obj))))
