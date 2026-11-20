"""Check pre-refinement declaration identity and compile the all-input comparison laws."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for key in ("baseline", "candidate", "sdk", "production", "out"):
    parser.add_argument("--" + key, type=lambda arg: Path(arg).resolve(), required=True)
args = parser.parse_args()
args.out.mkdir()
lean = args.sdk / "bin/lean"
assert "version 4.29.1," in subprocess.check_output([lean, "--version"], text=True)
hash_file = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
catalogue = json.loads(gzip.decompress((here.parent / "bindings.json.gz").read_bytes()))["nodes"]
baseline = json.loads(gzip.decompress((here.parent.parent / "bindings.json.gz").read_bytes()))["nodes"]
for module, node in baseline.items():
    if node["owner"] == "research":
        assert hash_file(args.baseline / (module + ".lean")) == node["sha256"], module
for module, node in catalogue.items():
    if node["owner"] == "research":
        assert hash_file(args.candidate / (module + ".lean")) == node["sha256"], module
        assert hash_file(args.candidate / "olean" / (module + ".olean")) == node["artifact"], module
subprocess.run([sys.executable, here / "verify-source.py", "--old", args.baseline, "--new", args.candidate,
                "--output", args.out / "extraction.json"], check=True)
assert json.loads((args.out / "extraction.json").read_text()) == json.loads((here / "final-extraction.json").read_text())

def run(folder, modules, previous=()):
    work = args.out / folder.name
    work.mkdir()
    lib = args.production / "lean/.lake/packages/Cli/.lake/build/lib/lean"
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,(work, *previous, args.candidate / "olean", lib))))
    for module in modules:
        src = work / (module + ".lean")
        shutil.copyfile(folder / src.name, src)
        log = subprocess.check_output([lean,"-j1","-DwarningAsError=true","-DmaxHeartbeats=200000",
                                      "-o",work / (module+".olean"),src],cwd=work,env=env)
        (work / (module+".log")).write_bytes(log)
    return work

generic = run(here, ["BaselineAction","ActionComparison","NormalDomain"])
assert (generic/"NormalDomain.log").read_bytes() == (here/"normal-domain.log").read_bytes()
stored = run(here/"soname",["OldLinked","OldVersion","OldRelocs","OldPublic","Sources","Equivalence","AllDomains"],[generic])
assert (stored/"AllDomains.log").read_bytes() == (here/"soname/AllDomains.log").read_bytes()
shutil.copyfile(here/"soname/check.py",stored/"check.py")
report = subprocess.check_output([sys.executable,stored/"check.py",args.baseline,args.candidate])
assert json.loads(report) == json.loads((here/"soname/record.json").read_text())

# The old source operations have the same body after injecting the original action reader.
proof = (here/"NormalDomain.lean").read_text()
for module, name, end in [
    ("NeededAction","qualifyStored","theorem stored_computes"),
    ("RemovalAction","qualifyRemoval","private local instance"),
    ("CommandSource","qualifyAdd","def qualifyRemove"),
    ("CommandSource","qualifyRemove","theorem add_reached"),
]:
    body = (args.candidate/(module+".lean")).read_text().split("def "+name+" (",1)[1].split(end,1)[0]
    body = body.replace("Soname.qualifyAction","original").replace("RawNeeded.qualifyStored","oldQualifyStored").replace("RawNeeded.qualifyRemoval","oldQualifyRemoval")
    assert ("def old"+name[0].upper()+name[1:]+" ("+body) in proof, name
print("Generic action, stored SONAME and normal NEEDED comparisons passed.")
