"""Authenticate the proof-only parent tier, then rebuild the normal and proof deltas."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOTS = ["Patchelf.CLI.Flags","Patchelf.Main","Ingress","DirectPublication","DependentFile",
         "BalancedPublication","ReplacePublication","CombinedPublication"]
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
args = argparse.ArgumentParser()
args.add_argument("lower", type=Path)
args.add_argument("parent_ledger", type=Path)
args.add_argument("sdk", type=Path, help="Lean 4.29.1 bin directory")
a = args.parse_args()
lower, sdk = a.lower.resolve(), a.sdk.resolve()
assert sha(a.parent_ledger) == (HERE / "parent.sha256").read_text().strip()
parent = json.loads(gzip.decompress(a.parent_ledger.read_bytes()))
target = json.loads(gzip.decompress((HERE / "bindings.json.gz").read_bytes()))
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    (root / "base").symlink_to(lower)
    work = root / "new"
    work.mkdir()
    (root / "version").write_text("0.19.3\n")
    for name, v in parent.items():
        for ext, digest in {".lean":v["source"], **v["facets"]}.items():
            rel = name.replace(".","/") + ext
            src, dst = lower / rel, work / rel
            assert sha(src) == digest, src
            dst.parent.mkdir(parents=True, exist_ok=True)
            if name in ROOTS:
                if ext == ".lean":
                    shutil.copyfile(src,dst)
            else:
                dst.symlink_to(src)
    for module in ["Flags","DirectPublication","DependentFile"]:
        subprocess.run(["patch","-p1","-i",HERE/(module+".patch")],cwd=work,check=True)
    shutil.copyfile(HERE/"Ingress.lean",work/"Ingress.lean")
    env = dict(os.environ,LEAN_PATH=str(work),PATH=f"{sdk}:{os.environ['PATH']}")
    for name in ROOTS:
        rel = name.replace(".","/")
        subprocess.run([sdk/"lean","-s","131072","-DwarningAsError=true","-o",rel+".olean",rel+".lean"],
                       cwd=work,env=env,check=True)
        assert sha(work/(rel+".lean")) == target[name]["source"]
        assert sha(work/(rel+".olean")) == target[name]["facets"][".olean"]
        lines = subprocess.check_output([sdk/"lean","--deps",rel+".lean"],cwd=work,env=env,text=True)
        modules = {str(Path(f).relative_to(work).with_suffix("")).replace("/",".")
                   for f in lines.splitlines() if Path(f).is_relative_to(work)}
        assert modules == set(target[name]["direct"]), name
    for name in ROOTS[2:]:
        subprocess.run([sdk/"leanchecker",name],cwd=work,env=env,check=True)
    actual = subprocess.check_output([sys.executable,HERE/"finite.py",root,HERE.parent,sdk/"lean"])
    assert json.loads(actual) == json.loads((HERE/"finite.json").read_text())
    print("Verified the named dependency branch, all three public results, and 79 ordinary calls per tier.")
