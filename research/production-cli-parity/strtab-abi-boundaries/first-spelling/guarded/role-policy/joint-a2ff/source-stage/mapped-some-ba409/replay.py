"""Compile the source-only publication certificate with the pinned producer imports."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

p=argparse.ArgumentParser()
for arg in ("research","production","sdk"):
    p.add_argument("--"+arg,type=Path,required=True)
p.add_argument("--fixture",type=Path,action="append",default=[])
args=p.parse_args()
here=Path(__file__).resolve().parent
sources=json.loads((here/"module-sources.json").read_text())
prod=args.production.resolve()
sdk=args.sdk.resolve()
actual=subprocess.check_output(["git","rev-parse","HEAD"],cwd=prod,text=True).strip()
if actual!=sources["production"]:
    raise ValueError("The adapter and writer proofs require production "+sources["production"])
with tempfile.TemporaryDirectory(prefix="patchelf-first-path-proof-") as tmp:
    stage=Path(tmp)
    for item in sources["modules"]:
        base={"here":here,"previous":here.parent,"research":args.research}[item["root"]]
        source=base/item["path"]
        if hashlib.sha256(source.read_bytes()).hexdigest()!=item["sha256"]:
            raise ValueError(f"File differs from recorded version: {source}")
        shutil.copyfile(source,stage/(item["module"]+".lean"))
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,(stage,prod/".lake/build/lib/lean",prod/".lake/packages/Cli/.lake/build/lib/lean"))))
    lean=sdk/"bin/lean"
    for item in sources["modules"]:
        name=item["module"]
        subprocess.run([lean,"-DwarningAsError=true","-o",name+".olean",name+".lean"],cwd=stage,env=env,check=True)
    if args.fixture:
        subprocess.run([lean,"--run","OrdinaryGrid.lean",*(f.resolve() for f in args.fixture)],cwd=stage,env=env,check=True)
