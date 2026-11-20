"""Compile the source-qualified literal one-key command on the pinned compiled product."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile

parser = argparse.ArgumentParser(description=__doc__)
for key in ("product","sdk","objects","out"):
    parser.add_argument("--" + key, type=Path, required=True)
a = parser.parse_args()
base = Path(__file__).resolve().parent
record = json.loads(gzip.decompress((base/"receipt.json.gz").read_bytes()))
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
prod = a.product.resolve()
assert subprocess.check_output(["git","-C",prod,"rev-parse","HEAD"],text=True).strip() == record["product"]
sdk = a.sdk.resolve()
lib = prod/"lean/.lake/build/lib/lean"
out = a.out.resolve()
out.mkdir(exist_ok=False)
archive=base.parent/"sources.tar.gz"
assert digest(archive)==record["archive"]
with tarfile.open(archive,"r:gz") as t:
    t.extractall(out,filter="data")
for entry in (lib/"Patchelf").rglob("*"):
    dest=out/entry.relative_to(lib)
    if entry.is_dir():
        dest.mkdir(exist_ok=True,parents=True)
    elif not dest.exists():
        dest.symlink_to(entry)
env={"HOME":os.environ["HOME"],"PATH":os.pathsep.join((str(sdk),os.environ["PATH"])),
     "LEAN_PATH":os.pathsep.join(map(str,(out,lib,prod/"lean/.lake/packages/Cli/.lake/build/lib/lean")))}
lean=[sdk/"lean","-j1","-DwarningAsError=true","-DmaxHeartbeats=200000"]
for name,r in record["productModules"].items():
    src=Path(*name.split(".")).with_suffix(".lean")
    assert digest(prod/"lean"/src)==r["source"],name
    assert digest(lib/src.with_suffix(".olean"))==r["artifact"],name
for name in record["order"]:
    src=out/Path(*name.split(".")).with_suffix(".lean")
    assert digest(src)==record["research"][name]["source"],name
    print(name,flush=True)
    subprocess.run([*lean,"-o",src.with_suffix(".olean"),src],env=env,cwd=out,check=True)
subprocess.run([*lean,out/"AuditSelected.lean"],env=env,cwd=out,check=True)
for name in ("SelectedMain", "Public136", "PublicObjects"):
    subprocess.run([sdk/"leanchecker",name],env=env,cwd=out,check=True)
files=[a.objects.resolve()/(role+"-"+observer) for role in ("same","shadow") for observer in ("object","provider")]
output=subprocess.check_output([*lean,"--run",out/"SelectedCases.lean",*files],env=env,cwd=out,text=True)
assert output.count("admitted before=5 after=5 changed=true")==4,output
print(output)
