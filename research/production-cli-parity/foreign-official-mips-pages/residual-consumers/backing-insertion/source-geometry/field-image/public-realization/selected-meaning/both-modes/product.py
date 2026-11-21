"""Build F400 class modules from Git, optionally reusing source- and facet-verified inputs."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p / ".git").exists())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--sdk", type=Path, required=True)
parser.add_argument("--destination", type=Path, required=True)
parser.add_argument("--base", type=Path, help="optional source-bound lean/lib prefix")
args = parser.parse_args()
rev = "f400bea0a4eff246562695bfc26b4ea419da0b17"
sdk = args.sdk.resolve() / "bin"
dest = args.destination.resolve()
dest.mkdir(parents=True)
lib, src = dest/"lib", dest/"lean"
env = dict(os.environ, LEAN_PATH=str(lib), PATH=str(sdk)+":"+os.environ["PATH"])
records = json.loads(gzip.decompress((here/"product.json.gz").read_bytes()))
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def verified(obj, expected):
    return all(obj.with_suffix(ext).is_file() and digest(obj.with_suffix(ext))==h for ext,h in expected.items())

def build(n):
    row = records[n]
    rel = Path(*n.split("."))
    f = src / rel.with_suffix(".lean")
    obj = lib / rel.with_suffix(".olean")
    f.parent.mkdir(parents=True, exist_ok=True)
    obj.parent.mkdir(parents=True, exist_ok=True)
    f.write_bytes(subprocess.check_output(["git","-C",repo,"show",rev+":lean/"+str(rel.with_suffix(".lean"))]))
    assert digest(f)==row["source"],n
    direct = {}
    for line in subprocess.check_output([sdk/"lean","--deps",f],env=env,text=True).splitlines():
        dep = Path(line)
        if dep.is_relative_to(sdk.parent):continue
        direct[".".join(dep.relative_to(lib).with_suffix("").parts)] = digest(dep)
    assert direct==row["direct"],n
    assert set(row["facets"])=={".olean",".olean.private",".olean.server",".ir"}
    copied = False
    if args.base:
        old = args.base / "lean" / rel.with_suffix(".lean")
        donor = args.base / "lib" / rel.with_suffix(".olean")
        if old.is_file() and digest(old)==row["source"] and verified(donor,row["facets"]):
            copy = os.link if donor.stat().st_dev==dest.stat().st_dev else shutil.copyfile
            for ext in row["facets"]:copy(donor.with_suffix(ext),obj.with_suffix(ext))
            copied = True
    if not copied:
        subprocess.run([sdk/"lean","--root",src,"-DwarningAsError=true","-o",obj,f],env=env,check=True)
    assert verified(obj,row["facets"]),n
    return copied

done = set()
reused = 0
try:
    while len(done)<len(records):
        ready = sorted(n for n in records.keys()-done if set(records[n]["direct"])<=done)
        assert ready
        for n in ready:
            reused += int(build(n))
            done.add(n)
except BaseException:
    shutil.rmtree(dest)
    raise
print(f"{len(done)} modules, {4*len(done)} verified facets; {reused} reused, {len(done)-reused} compiled")
