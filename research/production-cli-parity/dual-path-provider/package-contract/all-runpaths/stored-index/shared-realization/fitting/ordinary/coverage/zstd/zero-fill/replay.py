"""Replay against exact 027b modules and the four externally reproduced libzstd images."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
sdk, lib, *inputs = [Path(s).resolve() for s in sys.argv[1:]]
names = ["original.so", "candidate.so", "good.so", "upstream.so"]
if len(inputs) != len(names):
    raise SystemExit("usage: replay.py SDK_BIN PRODUCT_LIB ORIGINAL ORDINARY_CANDIDATE GOOD_RO CPP_OUTPUT")
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
manifest = json.loads((here / "sha256.json").read_text())
records = json.loads(gzip.decompress((here.parent / "borrowed-bindings.json.gz").read_bytes()))
seen = set()
def verify(module):
    if module in seen:
        return
    seen.add(module)
    row = records[module]
    base = lib.joinpath(*module.split("."))
    assert sha(base.with_suffix(".lean")) == row["source"], module
    for ext, digest in row["facets"].items():
        assert sha(base.with_suffix(ext)) == digest, (module, ext)
    for parent, digest in row["direct"].items():
        assert digest == records[parent]["facets"][".olean"], (module, parent)
        verify(parent)
verify("Patchelf.Elf.MappedPathSet")
with TemporaryDirectory(prefix="loaded-object-") as tmp:
    w = Path(tmp)
    env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ["PATH"], LEAN_PATH=str(w)+os.pathsep+str(lib))
    for f in ["Controls.lean","ZeroFill.lean"]:
        shutil.copyfile(here/f, w/f)
    for n, p in zip(names, inputs):
        assert sha(p)==manifest[n], n
        shutil.copyfile(p,w/n)
    subprocess.run([sys.executable,here/"variants.py"],check=True,cwd=w)
    for n in ["backed-source.so","backed-result.so"]:
        assert sha(w/n)==manifest[n], n
        names.append(n)
    def run(*cmd):
        return subprocess.run(cmd,cwd=w,env=env,check=True)
    run(sdk/"lean","-DwarningAsError=true","-o","ZeroFill.olean","ZeroFill.lean")
    assert sha(w/"ZeroFill.olean")==manifest["ZeroFill.olean"]
    run(sdk/"leanchecker","ZeroFill")
    actual=subprocess.check_output([sdk/"lean","-DwarningAsError=true","--run","Controls.lean",*names],cwd=w,env=env)
    assert actual==(here/"controls.log").read_bytes()
    print(actual.decode(),end="")
