"""Check the actual selector at a built, flat 3785 product prefix."""
import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p/".git").exists())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sdk_bin", type=Path)
parser.add_argument("prefix", type=Path)
args = parser.parse_args()
sdk, prefix = args.sdk_bin.resolve(), args.prefix.resolve()

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

joint = json.loads(gzip.decompress((here/"bindings.json.gz").read_bytes()))
parent = here.parent/"native-6873e3f04"/"main.json.gz"
assert digest(parent) == joint["parentLedgerSHA"]
modules = json.loads(gzip.decompress(parent.read_bytes()))["modules"]
for name, baseline in modules.items():
    item = joint["changed"].get(name, baseline)
    rel = Path(*name.split("."))
    if not name.startswith("Cli."):
        src = subprocess.check_output(["git","-C",repo,"show",f"{joint['candidate']}:lean/{rel}.lean"])
        assert sha256(src).hexdigest() == item["sourceSHA"], name
    for ext, wanted in item["facets"].items():
        assert digest((prefix/rel).with_suffix(ext)) == wanted, (name, ext)
    for dep, facets in item.get("setupBindings", {}).items():
        for ext, wanted in facets.items():
            assert digest((prefix/Path(*dep.split("."))).with_suffix("."+ext)) == wanted, (name,dep,ext)
with tempfile.TemporaryDirectory(prefix="actual-publication-choice-") as scratch:
    dest = Path(scratch)
    shutil.copyfile(here/"ActualChoice.lean", dest/"ActualChoice.lean")
    env = os.environ | {"LEAN_PATH": f"{dest}:{prefix}", "PATH": f"{sdk}:{os.environ['PATH']}"}
    subprocess.run([sdk/"lean","-DwarningAsError=true","-o","ActualChoice.olean","ActualChoice.lean"],
                   cwd=dest, env=env, check=True)
    assert digest(dest/"ActualChoice.olean") == joint["theoremSHA"]
    subprocess.run([sdk/"leanchecker","ActualChoice"],cwd=dest,env=env,check=True)
print(len(modules), "module records verified; compiled theorem and kernel passed")
