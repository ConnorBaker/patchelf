"""Recompile the relocation proof against the existing grouped 391 research tier."""
import argparse
import ast
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from aliases import create

p = argparse.ArgumentParser()
p.add_argument("lean", type=Path)
p.add_argument("imports", help="colon-separated directories from the 391 grouped research binding")
args = p.parse_args()
here = Path(__file__).resolve().parent
family = here.parents[2]
imports = [Path(s).resolve() for s in args.imports.split(":")]
pin = json.loads((here/"bindings.json").read_text())
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
for name,want in pin["directImports"].items():
    path = next(d/name for d in imports if (d/name).is_file())
    assert sha(path) == want, path

with tempfile.TemporaryDirectory() as tmp:
    t = Path(tmp)
    for name in ["HeaderRelocs", "HeaderRelocationCases", "Normal"]:
        shutil.copyfile(here/f"{name}.lean", t/f"{name}.lean")
    for name in ["free.elf", "provider.elf.prepared"]:
        (t/name).write_bytes(gzip.decompress((family/f"mode-only/native-799efe3a/fixtures/{name}.gz").read_bytes()))
    donor = family/"mode-only/native-799efe3a/replay.py"
    funcs = [f for f in ast.parse(donor.read_text()).body if isinstance(f,ast.FunctionDef) and f.name in {"records","roots","slots","prepare","prog"}]
    env = {"struct":struct}
    exec(compile(ast.Module(body=funcs,type_ignores=[]),str(donor),"exec"),env)
    (t/"split").write_bytes(env["prepare"]((t/"free.elf").read_bytes(),"split-order"))
    create(t/"provider.elf.prepared",t)
    cases = ["free.elf","provider.elf.prepared","split","rel4","rel8","one7","one8"]
    lean = args.lean.resolve()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[t,*imports])),
               PATH=str(lean.parent)+os.pathsep+os.environ["PATH"],
               RELOCATION_CASES=os.pathsep.join(str(t/c) for c in cases), RELOCATION_DIR=str(t))
    def run(cmd):
        return subprocess.check_output(cmd,cwd=t,env=env,text=True,stderr=subprocess.STDOUT)
    print(run([lean,"-DwarningAsError=true","-o","HeaderRelocs.olean","HeaderRelocs.lean"]),end="")
    assert sha(t/"HeaderRelocs.olean") == pin["artifact"]
    run([lean.with_name("leanchecker"),"HeaderRelocs"])
    for mod,evidence in [("HeaderRelocationCases","cases.txt"),("Normal","normal.txt")]:
        result = run([lean,"-DwarningAsError=true",f"{mod}.lean"])
        assert result == (here/evidence).read_text(), result
    print("Seven original-source cases and both literal CLI modes matched.")
