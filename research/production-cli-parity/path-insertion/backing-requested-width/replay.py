"""Rebuild the full matched research caller on the isolated origin-returning production tree."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

parser = argparse.ArgumentParser(description=__doc__)
for name in ("product", "sdk", "true", "out"):
    parser.add_argument("--" + name, required=True, type=Path)
a = parser.parse_args()
here = Path(__file__).resolve().parent
pr, sdk, out = [p.resolve() for p in (a.product, a.sdk, a.out)]
out.mkdir(parents=True, exist_ok=False)
old = "7542460b78d13a292866e8bec077e867fa9baf2f"
trial = "0a4fd0ebc2ab4ad3f537aa6ef04fba1c8d8689f6"
public = "cd5381258a7b7bc8d6ad6855290ac59ac8f7eda5"
watched = "8c3585d65868512a0455863df280b1650fa1a69b"
equivalence = "086f232069f5efb80b2dbad102edf984e4195d51"
archive = "research/production-cli-parity/verdef-cleanup/ordered-occurrences/joint-5318/host-successors/"
watch = "research/production-cli-parity/path-insertion/occupied-path-choice/"
equality = "research/lean-api-audits/backing-origin-equivalence/"
def git(*args):
    return subprocess.check_output(["git", "-C", pr.parent, *args])
def read(revision, path):
    return git("show", revision + ":" + path)
assert git("rev-parse", "HEAD").decode().strip() == trial
src, obj = out / "src", out / "olean"
src.mkdir()
obj.mkdir()
for path in ("role-aware-091/sources.tar.gz", "occupied-754/source-delta.tar.gz"):
    with tarfile.open(fileobj=io.BytesIO(read(public, archive + path)), mode="r:gz") as ar:
        for member in ar:
            assert member.isfile() and member.name == Path(member.name).name and member.name.endswith(".lean")
            (src / member.name).write_bytes(ar.extractfile(member).read())
def patch(directory, name):
    subprocess.run(["patch", "--batch", "-p1", "-i", here / (name + ".patch")], cwd=directory, check=True)
patch(src, "PoolRead")
modules = {p.stem:p for p in src.glob("*.lean")}
expected = json.loads(gzip.decompress((here / "observed/proof-bindings.json.gz").read_bytes()))
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
assert modules.keys() == expected.keys()
assert all(sha(p) == expected[n]["source"] for n,p in modules.items())
deps = {n:{k for line in p.read_text().splitlines() if line.startswith("import ")
           for k in line.split()[1:] if k in modules} for n,p in modules.items()}
env = {k:os.environ[k] for k in ("HOME", "PATH")}
env["LEAN_PATH"] = os.pathsep.join(map(str, (obj, pr/".lake/build/lib/lean", pr/".lake/packages/Cli/.lake/build/lib/lean")))
lean = [sdk/"bin/lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000", "-j1"]
def compile_one(name):
    subprocess.run([*lean, "-o", obj/(name+".olean"), name+".lean"], cwd=src, env=env, check=True)
schedule = TopologicalSorter(deps)
schedule.prepare()
with ThreadPoolExecutor(max_workers=4) as pool:
    while schedule.is_active():
        batch = schedule.get_ready()
        list(pool.map(compile_one, batch))
        schedule.done(*batch)
for name in ["Backing754", "Eq", "SelectedCaller"]:
    (src/(name+".lean")).write_bytes((here/"SelectedCaller.lean").read_bytes() if name == "SelectedCaller"
                                      else read(equivalence, equality+name+".lean"))
    compile_one(name)
pkg = out / "watched-package"
for path in git("ls-tree", "-r", "--name-only", watched, watch).decode().splitlines():
    rel = Path(path).relative_to(watch)
    if rel.parts[0] in ("src","controls") or str(rel) in ("replay.py", "cost.py"):
        target = pkg/rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(read(watched, path))
patch(pkg/"src", "ObserveOccupied")
(pkg/"src/BackingLength.lean").unlink()
script = pkg/"replay.py"
body = script.read_text()
assert body.count(old) == 1 and body.count('"BackingLength",') == 1
script.write_text(body.replace(old, trial).replace('"BackingLength",', ''))
subprocess.run([sys.executable, script, "--sdk", sdk, "--product", pr, "--parent", out,
                "--true", a.true.resolve(), "--out", out/"watched"], check=True)
assert (out/"watched/results.json").read_bytes() == read(watched, watch+"observed/final.json")
print("Rebuilt 72 research modules, checked the NEEDED observer and matched all 16 paired outcomes.")
