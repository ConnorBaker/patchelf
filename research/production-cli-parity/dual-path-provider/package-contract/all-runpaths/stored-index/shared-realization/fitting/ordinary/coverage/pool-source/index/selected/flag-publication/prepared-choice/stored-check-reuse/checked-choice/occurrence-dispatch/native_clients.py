"""Bind the freshly elaborated dispatch clients' final kernel/axiom audit to native 599 and the old client graph."""
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import subprocess
import sys
import tempfile

p = argparse.ArgumentParser(description=__doc__)
for arg in ("sdk","product","cli","upper","receipt"):
    p.add_argument(arg,type=Path)
args = p.parse_args()
sdk,product,cli,upper,receipt = (x.resolve() for x in vars(args).values())
here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify_imports import original, observe
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
source = here/"normal-native-599b3eb9/main.json.gz"
assert sha(source) == "23ac274eadb6ff2e786cba375a5f885733ec1b8f97ec3a07718d0be889bbbeaa"
native = json.loads(gzip.decompress(source.read_bytes()))
assert sha(sdk/"lean") == native["sdk"]["lean"]
original(native,product,sdk)
modules = native["modules"].copy()
prior = json.loads(gzip.decompress((here.parent/"aot-clients.json.gz").read_bytes()))
current = json.loads((here/"results.json").read_text())["upperClients"]
env = dict(os.environ, PATH=str(sdk)+":"+os.environ["PATH"], LEAN_PATH=":".join(map(str,[upper,cli,product])))
for n,record in current.items():
    lean = upper/(n+".lean")
    assert sha(lean) == record["new"] and prior["clients"][n]["source"] == record["old"]
    listed = subprocess.check_output([sdk/"lean","--deps",lean],cwd=upper,env=env,text=True)
    direct = set()
    for f in map(Path,listed.splitlines()):
        for root in [upper,cli,product]:
            if f.is_relative_to(root):
                direct.add(".".join(f.relative_to(root).with_suffix("").parts))
    assert direct == set(prior["clients"][n]["direct"])
    modules[n] = {"sourceSHA":sha(lean),"direct":sorted(direct),
                  "facets":{ext:sha(lean.with_suffix(ext)) for ext in prior["clients"][n]["facets"]}}
modules["UpperAudit"] = {"direct":["StoredOriginal","FirstCandidate"]}
with tempfile.TemporaryDirectory(prefix="occurrence-native-bindings-") as tmp:
    trace = Path(tmp)/"open"
    audit = subprocess.check_output(["strace","-qq","-ff","-e","openat","-o",trace,sdk/"lean",
                                    "-DwarningAsError=true","-DmaxHeartbeats=200000","UpperAudit.lean"],
                                    cwd=upper,env=env,text=True)
    verified = observe(trace,upper,[upper,cli,product],"UpperAudit",modules)
data = {"source":native["source"],"native":native["native"],"nativeLedger":sha(source),
        "compiler":sha(sdk/"lean"),"audit":audit.splitlines(),"loaded":verified,
        "clients":{n:modules[n] for n in current}}
receipt.write_bytes(gzip.compress(json.dumps(data,sort_keys=True).encode(),mtime=0))
print("12 client sources and direct import sets,",len(verified),"project modules in the joined final kernel/axiom audit")
