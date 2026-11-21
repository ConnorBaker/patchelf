"""Recompile both production proofs and their exact operation-adapter caller."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p / ".git").exists())
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--sdk", required=True, type=Path, help="Lean 4.29.1 distribution directory")
sdk = args.parse_args().sdk.resolve()
records = json.loads(gzip.decompress((here/"bindings.json.gz").read_bytes()))
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    lib = root/"lib"
    env = dict(os.environ, PATH=str(sdk/"bin")+os.pathsep+os.environ["PATH"], LEAN_PATH=str(lib))
    def run(*cmd):
        return subprocess.check_output(cmd, env=env, cwd=root)
    for phase, pin in (("old", records["baseline"]), ("new", records["candidate"])):
        for name, claim in records[phase].items():
            rel = Path(*name.split("."))
            source = root/"src"/rel.with_suffix(".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(run("git","-C",repo,"show",pin+":lean/"+str(rel.with_suffix(".lean"))))
            assert sha(source)==claim["source"],name
            actual = {}
            for line in run(sdk/"bin/lean","--deps",source).decode().splitlines():
                path = Path(line)
                where = lib if path.is_relative_to(lib) else sdk/"lib/lean"
                actual[str(path.relative_to(where))] = sha(path)
            assert actual==claim["deps"],name
            obj = lib/rel.with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            run(sdk/"bin/lean","-DwarningAsError=true","--root=src","-o",obj,source)
            for ext, expected in claim["facets"].items():
                assert sha(lib/rel.with_suffix("."+ext))==expected,(name,ext)
        for name in ("ByteRoundtrip","OpAdapterPreservation"):
            run(sdk/"bin/leanchecker","Patchelf.Elf."+name)
        assert run(sdk/"bin/lean","-DwarningAsError=true",here/"Audit.lean")== (here/"audit.txt").read_bytes()
    print("Both complete proof closures, four kernels, axiom reports and DYNAMIC controls matched.")
