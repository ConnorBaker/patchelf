"""Compile the frozen reader and replay the actual emitted-file query."""
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

packet = Path(__file__).resolve().parent
sdk, out = (Path(arg).resolve() for arg in sys.argv[1:])
out.mkdir(exist_ok=False)
source, lib = out/"source", out/"lib"
source.mkdir()
lib.mkdir()

def archive(name):
    with gzip.open(packet/(name+".json.gz"),"rt") as data:
        return json.load(data)

texts = archive("sources")
ledger = archive("CacheFreeSource-bindings")
assert texts.keys() == ledger.keys()
env = dict(os.environ, LEAN_PATH=str(lib), PATH=str(sdk)+":"+os.environ["PATH"])
built = set()

def build(name):
    if name in built:
        return
    entry = ledger[name]
    for dep, digest in entry["deps"].items():
        assert ledger[dep]["artifact"] == digest
        build(dep)
    rel = Path(*name.split("."))
    src = source/rel.with_suffix(".lean")
    src.parent.mkdir(parents=True, exist_ok=True)
    src.write_bytes(texts[name].encode())
    assert sha256(src.read_bytes()).hexdigest() == entry["source"]
    artifact = lib/rel.with_suffix(".olean")
    artifact.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run([sdk/"lean","-DwarningAsError=true","-o",artifact,
                    rel.with_suffix(".lean")],cwd=source,env=env,check=True)
    built.add(name)

build("CacheFreeSource")
assert built == ledger.keys()
subprocess.run([sdk/"leanchecker","CacheFreeSource"],env=env,check=True)
fixtures = archive("fixtures")
files = ["cpp-cache", "alias-0.so", "alias-1.so", "version-alias.so"]
assert set(files) == fixtures.keys()
for name in files:
    data = bytes.fromhex(fixtures[name]["bytes"])
    assert sha256(data).hexdigest() == fixtures[name]["sha256"]
    (out/name).write_bytes(data)
run = subprocess.check_output([sdk/"lean","--run",packet/"source/CacheFreeControls.lean",*files],
                              env=env,cwd=out,text=True)
expected = [s.rsplit("/",1)[-1] for s in (packet/"cache-free-controls.log").read_text().splitlines()]
assert run.splitlines() == expected, run
print(run,end="")
