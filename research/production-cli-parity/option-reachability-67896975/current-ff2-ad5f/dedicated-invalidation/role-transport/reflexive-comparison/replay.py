"""Rebuild the one changed leaf against the frozen role-transport interfaces."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("upper", type=Path, help="Frozen 16-module role-transport tier")
parser.add_argument("lower", type=Path, help="Frozen product and ParentTransport interfaces")
parser.add_argument("sdk", type=Path, help="Lean 4.29.1 bin directory")
args = parser.parse_args()
here = Path(__file__).resolve().parent
packet = here.parent
graph = json.loads(gzip.decompress((packet/"bindings.json.gz").read_bytes()))
tiers = [args.upper.resolve(),args.lower.resolve()]
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()

with tempfile.TemporaryDirectory() as scratch:
    work = Path(scratch)
    env = dict(os.environ,PATH=str(args.sdk.resolve())+":"+os.environ["PATH"],
               LEAN_PATH=os.pathsep.join(map(str,[work,*tiers])))
    def run(*cmd):
        return subprocess.check_output(cmd,cwd=work,env=env,text=True)
    for name,rec in graph.items():
        for dependency,expected in rec["deps"].items():
            leaf = Path(*dependency.split(".")).with_suffix(".olean")
            artifact = next(root/leaf for root in tiers if (root/leaf).is_file())
            assert digest(artifact)==expected, (name,dependency)
    for name in ["BothGuards","Run","DebugControl"]:
        source = packet/"source"/(name+".lean")
        assert digest(source)==graph[name]["source"]
        (work/source.name).write_bytes(source.read_bytes())
    run("patch","BothGuards.lean",str(here/"BothGuards.patch"))
    print(run("lean","-DwarningAsError=true","-o","BothGuards.olean","BothGuards.lean").strip())
    run("leanchecker","BothGuards")
    original = gzip.decompress((packet/"cpp-cache.gz").read_bytes())
    (work/"cpp-cache").write_bytes(original)
    alias = bytearray(original)
    for pos,value in json.loads((packet/"alias-edits.json").read_text()):
        alias[pos]=value
    (work/"version-alias.so").write_bytes(alias)
    for program,inputs,log in [("Run",["cpp-cache","version-alias.so"],"results.log"),
                               ("DebugControl",["cpp-cache"],"debug-control.log")]:
        got=run("lean","-DwarningAsError=true","--run",program+".lean",*inputs)
        assert got == (packet/log).read_text(), program
    print("Complete parent binding graph, successor kernel and five controls passed.")
