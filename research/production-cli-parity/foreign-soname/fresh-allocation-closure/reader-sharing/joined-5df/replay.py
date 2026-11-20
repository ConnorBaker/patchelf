"""Rebuild the joined public readers, optionally reusing the verified seven-module NEEDED core."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

here = Path(__file__).resolve().parent
parent = here.parent
parser = argparse.ArgumentParser(description=__doc__)
for name in ("sdk", "production", "out", "shared-core", "fresh-cases", "stored-cases"):
    parser.add_argument("--" + name, type=lambda s: Path(s).resolve(), required=name in ("sdk","production","out"))
a = parser.parse_args()
lean = a.sdk / "bin/lean"
prod = a.production / "lean"
lib = prod / ".lake/build/lib/lean"
cli = prod / ".lake/packages/Cli"
clib = cli / ".lake/build/lib/lean"
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
read = lambda f: json.loads(gzip.decompress(f.read_bytes()))
nodes = read(here / "bindings.json.gz")["nodes"]
facets = read(here / "facets.json.gz")
owned = {m for m,row in nodes.items() if row["owner"] == "research"}
core = {"Patchelf/Elf/ClassViewFrame", "Patchelf/Elf/ClassDynamicReadback", "MappedElection",
        "NoteMemoryView", "SonameProjection", "NeededAction", "RemovalAction"}
for checkout, commit in [(a.production,"5dfb78bf446ad9af39fbd4bf287079a4358551de"),
                         (cli,"7802da01beb530bf051ab657443f9cd9bc3e1a29")]:
    assert subprocess.check_output(["git","-C",checkout,"rev-parse","HEAD"],text=True).strip() == commit
assert "version 4.29.1," in subprocess.check_output([lean,"--version"],text=True)
assert sha(prod / ".lake/build/bin/patchelf") == "994dbd18289414d727358fc4f0a424856b73848888d55f6941d02ffa358ea7c0"
a.out.mkdir()
stage = a.out / "proof"
obj = stage / "olean"
obj.mkdir(parents=True)
for m in nodes.keys() - owned:
    src, art = (cli, clib) if nodes[m]["owner"] == "Cli" else (prod, lib)
    assert sha(src/(m+".lean")) == nodes[m]["sha256"], m
    for extension, want in facets[m].items():
        assert sha(art/(m+extension)) == want, (m,extension)
for original in lib.rglob("*"):
    rel = original.relative_to(lib)
    to = obj/rel
    if original.is_dir():
        to.mkdir(exist_ok=True)
    elif not any(rel.as_posix().startswith(m+".") for m in owned):
        to.symlink_to(original)

with tarfile.open(parent.parent/"sources.tar.gz") as archive:
    for m in owned:
        name = m+".lean"
        options = [here/"changed"/name, parent/"changed"/name, parent.parent/"joined-5a/sources"/name]
        source = next((p for p in options if p.is_file()), None)
        data = source.read_bytes() if source else archive.extractfile(name).read()
        to = stage/name
        to.parent.mkdir(parents=True, exist_ok=True)
        to.write_bytes(data)
        assert sha(to) == nodes[m]["sha256"], m

done = set()
if a.shared_core:
    for m in core:
        assert sha(a.shared_core/(m+".lean")) == nodes[m]["sha256"], m
        for ext, want in facets[m].items():
            f = a.shared_core/(m+ext)
            assert sha(f) == want, (m,ext)
            (obj/(m+ext)).symlink_to(f)
    done.update(core)
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,(obj,clib))))
flags = ["-j1","-DwarningAsError=true","-DmaxHeartbeats=200000"]
def compile_module(m):
    subprocess.run([lean,*flags,"-o",obj/(m+".olean"),stage/(m+".lean")],cwd=stage,env=env,check=True)
    for ext, want in facets[m].items():
        assert sha(obj/(m+ext)) == want, (m,ext)

with ThreadPoolExecutor(max_workers=3) as pool:
    while todo := owned-done:
        ready = sorted(m for m in todo if (set(nodes[m]["deps"]) & owned) <= done)
        assert ready
        list(pool.map(compile_module,ready))
        done.update(ready)
audit = subprocess.check_output([lean,*flags,here/"Audit.lean"],cwd=stage,env=env)
assert audit == (here/"audit.txt").read_bytes()
print(audit.decode(),end="")
bindings = a.out/"bindings.json.gz"
subprocess.run([sys.executable,here/"inventory.py",stage,a.production,a.sdk,bindings],check=True)
assert read(bindings) == read(here/"bindings.json.gz")
if a.stored_cases:
    shutil.copy(parent/"VerifySoname.lean",stage/"VerifySoname.lean")
    subprocess.run([lean,*flags,"-o",obj/"VerifySoname.olean",stage/"VerifySoname.lean"],cwd=stage,env=env,check=True)
for cases, driver, expected in [(a.stored_cases,parent/"EvalCommand.lean","stored.tsv"),
                                (a.fresh_cases,parent.parent/"EvalFresh.lean","fresh.tsv")]:
    if cases:
        output = subprocess.check_output([lean,*flags,driver],cwd=stage,env=dict(env,SONAME_CASES=str(cases)))
        assert output == (parent/expected).read_bytes()
        (a.out/expected).write_bytes(output)
