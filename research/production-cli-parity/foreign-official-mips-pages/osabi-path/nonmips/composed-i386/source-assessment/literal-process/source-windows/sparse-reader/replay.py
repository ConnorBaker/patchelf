"""Replay the sparse candidate against the shared 8cc source/facet ledger."""
import argparse
from functools import cache
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser()
for name in ["repo", "sdk", "selected", "model", "outer", "published"]:
    parser.add_argument("--"+name, required=True, type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
ledger = json.load(gzip.open(here.parent/"bindings.json.gz"))
tiers = [x.resolve() for x in [args.published, args.outer, args.model, args.selected]]
sdk = args.sdk.resolve()/"bin"
repo = args.repo.resolve()
def checked(*cmd, **kwargs):
    return subprocess.run(cmd, check=True, **kwargs)

@cache
def closure(name):
    return {name}.union(*(closure(k) for k in ledger[name]["imports"]))

def gitfile(spec):
    return subprocess.check_output(["git", "-C", repo, "show", spec])

with tempfile.TemporaryDirectory() as temp:
    root = Path(temp)
    lib = root/"lib"
    lib.mkdir()
    (root/"version").write_bytes(gitfile("8cc2ddd89:version"))
    input_path = root/"upstream"
    input_path.write_bytes(gitfile("2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"))
    env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ["PATH"], LEAN_PATH=str(lib), I386_INPUT=str(input_path))
    def lean(file, save=True):
        cmd = [sdk/"lean", "-s","131072", "-DwarningAsError=true"]
        if save: cmd += ["-o",file.with_suffix(".olean")]
        return subprocess.check_output([*cmd,file], env=env, cwd=lib, text=True)
    changed = "Patchelf.Elf.StoredNeeded"
    bound = set()
    def build(m):
        if m in bound or m=="QueryTrace": return
        for child in ledger[m]["imports"]: build(child)
        rel = Path(*m.split("."))
        dest = lib/rel
        dest.parent.mkdir(exist_ok=True, parents=True)
        donor = next(t/rel for t in tiers if (t/rel.with_suffix(".olean")).is_file())
        for suffix, key in [(".lean","source"),(".olean","olean")]:
            assert hashlib.sha256(donor.with_suffix(suffix).read_bytes()).hexdigest() == ledger[m][key], m
        if changed in closure(m):
            target = dest.with_suffix(".lean")
            shutil.copyfile(donor.with_suffix(".lean"), target)
            if m in [changed,"WindowCache"]:
                patch = "product.patch" if m==changed else "window.patch"
                checked("patch","--quiet",target,here/patch)
            lean(rel.with_suffix(".lean"))
        else:
            for x in donor.parent.glob(donor.name+".*"):
                if x.is_file(): (dest.parent/x.name).symlink_to(x)
        bound.add(m)
    for m in ["PublicationResources", "I386Process"]:
        build(m)
        checked(sdk/"leanchecker",m,env=env,cwd=lib)
    new = json.load(gzip.open(here/"bindings.json.gz"))
    assert set(new)==bound
    def digest(file): return hashlib.sha256(file.read_bytes()).hexdigest()
    for mod,row in new.items():
        path = lib/Path(*mod.split("."))
        assert digest(path.with_suffix(".lean"))==row["source"],mod
        assert digest(path.with_suffix(".olean"))==row["olean"],mod
    original = gitfile("8cc2ddd89:lean/Patchelf/Elf/StoredNeeded.lean").decode()
    q = original[original.index("structure Q ("):original.index("abbrev Words")]
    tables = original[original.index("def tables (size"):original.index("def select (size")]
    (lib/"Baseline.lean").write_text("import Patchelf.Elf.StoredNeeded\nopen Patchelf Elf ClassView StoredNeeded\nnamespace Baseline\n"+q+tables+"end Baseline\n")
    shutil.copyfile(here/"Exact.lean",lib/"Exact.lean")
    lean(Path("Baseline.lean")); lean(Path("Exact.lean"))
    checked(sdk/"leanchecker","Exact",env=env,cwd=lib)
    checked(sdk/"lean","--run",here/"Cutoffs.lean",input_path,env=env,cwd=lib)
    assert lean(here/"Calls.lean",False)==(here/"sparse.log").read_text()
    checked("python3",here.parent/"alias-review/replay.py",env=env)
    print(len(bound),"modules in the resource/process union, plus exact comparator and actual IO controls")
