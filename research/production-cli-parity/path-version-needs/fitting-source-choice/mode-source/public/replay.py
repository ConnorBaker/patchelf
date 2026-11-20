"""Rebuild the public proof against the checked joint mode packet and run caller-supplied fixtures."""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import shutil

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--sdk", type=Path, required=True)
p.add_argument("--product", type=Path, required=True)
p.add_argument("--checked-imports", type=Path, required=True)
p.add_argument("--out", type=Path, required=True)
p.add_argument("files", type=Path, nargs="*")
a = p.parse_args()
here = Path(__file__).resolve().parent
src = here / "source"
out = a.out.resolve()
out.mkdir(parents=True, exist_ok=False)
lib = out / "imports"
lib.mkdir()
for old in [a.checked_imports.resolve(), a.product.resolve()/".lake/build/lib/lean",
            a.product.resolve()/".lake/packages/Cli/.lake/build/lib/lean"]:
    for base, _, files in os.walk(old, followlinks=True):
        path = Path(base)
        target = lib / path.relative_to(old)
        target.mkdir(parents=True, exist_ok=True)
        for file in files:
            link = target / file
            if not link.exists():
                link.symlink_to((path/file).resolve())
env = dict(os.environ, LEAN_PATH=str(lib))
stage = out/"source"
stage.mkdir()
compiler = [a.sdk.resolve()/"bin/lean", "-DwarningAsError=true", "--root="+str(stage)]
reused = json.loads((here/"reused.json").read_text())
for m in (here/"order.txt").read_text().split():
    dest = lib/(m+".olean")
    if dest.is_symlink():
        dest.unlink()
    source = src/(m+".lean")
    staged = stage/source.name
    if m in reused:
        r = reused[m]
        obj = r["file"] if "file" in r else r["pool"]
        content = subprocess.check_output(["git","show",r["commit"]+":"+obj],cwd=here)
        if "pool" in r:
            content = json.loads(gzip.decompress(content))[r["module"]].encode()
        staged.write_bytes(content)
    else:
        if not source.exists():
            source = here.parent/(m+".lean")
        shutil.copyfile(source,staged)
    subprocess.run([*compiler,"-o",dest,staged],env=env,check=True,cwd=stage)
if a.files:
    files = [f.resolve() for f in a.files]
    results = out/"predicted"
    results.mkdir()
    shutil.copyfile(src/"PublishedCases.lean",stage/"PublishedCases.lean")
    subprocess.run([*compiler,"--run",stage/"PublishedCases.lean",results,*files],env=env,check=True,cwd=stage)
