"""Replay the guest on archived normal outputs, optionally recompute the A75 Lean writes."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

def digest(b): return hashlib.sha256(b).hexdigest()

p=argparse.ArgumentParser()
p.add_argument("kit",type=Path)
p.add_argument("--lean-bin",type=Path)
a=p.parse_args()
here=Path(__file__).resolve().parent
repo=Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],cwd=here,text=True).strip())
parent=here.parent.relative_to(repo)
def git(path):
    return subprocess.check_output(["git","show",f"cb3d0473f:{path}"],cwd=repo)
cases=json.loads((here/"guest.json").read_bytes())
expected={c["file"]:c["sha"] for c in cases}
kit=a.kit.resolve()
for name,h in json.loads(git(parent/"manifest.json"))["files"].items():
    if name.startswith("guest/"):
        assert digest((kit/name[6:]).read_bytes())==h,name
with tempfile.TemporaryDirectory(prefix="dependency-consumer-") as td:
    d=Path(td)
    subprocess.run([sys.executable,here.parent/"recover.py",repo,d/"data"],check=True)
    with tarfile.open(fileobj=io.BytesIO(git(parent/"emitted-files.tar.gz")),mode="r:gz") as t:
        for local,member in [("before","native/add-needed-anchor-c5b/foo-bar"),
                             ("before.old","repair/add-needed-anchor.2-foo")]:
            (d/local).write_bytes(t.extractfile(member).read())
    subprocess.run([sys.executable,here/"source.py"],cwd=d,check=True)
    (d/"short.old").write_bytes(gzip.decompress((here/"short.old.gz").read_bytes()))
    if a.lean_bin:
        sdk=a.lean_bin.resolve()
        env=dict(os.environ)
        env["PATH"]=str(sdk)+os.pathsep+env["PATH"]
        env["LEAN_PATH"]=str(d)+os.pathsep+env["LEAN_PATH"]
        shutil.copyfile(here/"Projection.lean",d/"Projection.lean")
        subprocess.run([sdk/"lean","-DwarningAsError=true","-o","Projection.olean","Projection.lean"],cwd=d,env=env,check=True)
        subprocess.run([sdk/"leanchecker","Projection"],cwd=d,env=env,check=True)
        assert subprocess.check_output([sdk/"lean",here/"Test.lean"],cwd=d,env=env)==gzip.decompress((here/"final.log.gz").read_bytes())
    else:
        (d/"before.out").write_bytes((d/"before.old").read_bytes())
        (d/"short.out").write_bytes(gzip.decompress((here/"short.out.gz").read_bytes()))
    for n,h in expected.items(): assert digest((d/n).read_bytes())==h,n
    actual=subprocess.check_output([sys.executable,here/"guest.py",d,kit])
    assert json.loads(actual)==cases
    print("PASS six SHA-256 files and 24 stock executions")
