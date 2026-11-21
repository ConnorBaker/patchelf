"""Replay on the frozen 508 direct compiler prefix and optional three-file package execution kit."""
from pathlib import Path
import gzip
import hashlib
import json
import os
import shutil
import subprocess as sp
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
base, sdk = map(lambda a: Path(a).resolve(), sys.argv[1:3])
ledger = json.loads(gzip.decompress((here.parent/"original/initial508.gz").read_bytes()))
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
for n,row in ledger.items():
    path = base.joinpath(*n.split("."))
    for ext,sha in {".lean":row["source"],**row["facets"]}.items():
        assert digest(Path(str(path)+ext))==sha,(n,ext)
    assert all(ledger[k]["facets"][".olean"]==v for k,v in row["direct"].items())
with tempfile.TemporaryDirectory(prefix="add-relro-proof-") as d:
    w=Path(d)
    env=dict(os.environ,PATH=str(sdk)+os.pathsep+os.environ["PATH"],LEAN_PATH=str(w)+os.pathsep+str(base))
    def run(cmd):
        return sp.check_output(cmd,cwd=w,env=env,text=True)
    for n in ["Relro.lean","Check.lean"]:
        shutil.copyfile(here/n,w/n)
    run([sdk/"lean","-DwarningAsError=true","-o","Relro.olean","Relro.lean"])
    assert digest(w/"Relro.olean") == (here/"kernel.sha256").read_text().strip()
    run([sdk/"leanchecker","Relro"])
    (w/"inputs").mkdir()
    (w/"data").mkdir()
    (w/"lld").mkdir()
    with tarfile.open(here.parent.parent/"fixtures.tar.gz") as t:
        for n in ["ordinary","large","libfoo.so","libbar.so"]:
            b=t.extractfile("lld/"+n).read()
            (w/"inputs"/n).write_bytes(b)
            (w/("data" if n in ("ordinary","large") else "lld")/n).write_bytes(b)
    for n in ["place","compact"]:
        shutil.copyfile(here.parent/(n+".py"),w/(n+".py"))
        run([sys.executable,w/(n+".py")])
    for n in ["ordinary","large"]:
        for suffix in [".compact",".placed"]:
            shutil.copyfile(w/(n+suffix),w/"data"/(n+suffix))
    run([sys.executable,here/"short.py"])
    assert run([sdk/"lean","Check.lean"]) == (here/"check.log").read_text()
    assert run([sys.executable,here/"observe.py"]) == (here/"permissions.log").read_text()
    if len(sys.argv)==4:
        (w/"guest").symlink_to(Path(sys.argv[3]).resolve(strict=True))
        assert run([sys.executable,here/"guests.py"]) == (here/"guest.log").read_text()
print("checked actual page-origin theorem, four normal commands, eighteen permission rows")
