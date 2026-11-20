"""Check the physical-window leaves against the recorded 9e elected-reader proof."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for opt in ("sdk", "product", "parent", "out"):
    parser.add_argument("--"+opt, type=Path, required=True)
args = parser.parse_args()
sdk, product, parent, out = (getattr(args, k).resolve() for k in ("sdk","product","parent","out"))
out.mkdir(exist_ok=False, parents=True)
build = out/"build"
build.mkdir()
packet = Path(__file__).resolve().parent
prior = parent/"build"
lib = product/".lake/build/lib/lean"
env = dict(os.environ, PATH=str(sdk/"bin")+os.pathsep+os.environ["PATH"], LEAN_PATH=os.pathsep.join(map(str, [
    build, prior, lib, product/".lake/packages/Cli/.lake/build/lib/lean"])))
def run(argv):
    result = subprocess.run(list(map(str,argv)), cwd=build, env=env, capture_output=True)
    output = (result.stdout+result.stderr).decode()
    if result.returncode: raise RuntimeError(f"{argv}: {output}")
    return output

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def read_report(p):
    return json.loads(gzip.decompress(p.read_bytes()))

ref = read_report(packet.parent/"elected/bindings.json.gz")
report = read_report(parent/"bindings.json.gz")
revision = run(["git","-C",product,"rev-parse","HEAD"]).strip()
assert revision == report["authority"] == ref["authority"] == "9e5495de182db9f7df58538016358a496d88cf9d"
sdk_version = run([sdk/"bin/lean","--version"]).strip()
assert sdk_version == report["sdk"] == ref["sdk"]
research, production = report["research"], report["product"]
checked = {}
def rel(name, ext):
    return Path(*name.split(".")).with_suffix(ext)
def inherited(name):
    if name in checked: return
    if name in research:
        row, old = research[name], ref["research"][name]
        assert row["imports"] == old["imports"]
        for ext, field in [(".lean","source"),(".olean","olean")]:
            assert digest(prior/rel(name,ext)) == row[field] == old[field]
        edges = row["imports"]
    else:
        row = production[name]
        assert row == ref["product"][name]
        assert digest(lib/rel(name,".olean")) == row["olean"]
        assert digest(product/rel(name,".lean")) == row["source"]
        edges = row["facets"]
    checked[name] = row
    for dep in edges: inherited(dep)
def compile_leaf(name):
    src = build/(name+".lean")
    if not src.exists(): shutil.copyfile(packet/src.name,src)
    edges = {}
    for raw in run([sdk/"bin/lean","--deps",src]).splitlines():
        obj = Path(raw).resolve()
        if obj.is_relative_to(sdk/"lib/lean"): continue
        directory = next(p for p in (build, prior, lib) if obj.is_relative_to(p))
        dep = ".".join(obj.relative_to(directory).with_suffix("").parts)
        if directory != build: inherited(dep)
        assert digest(obj) == checked[dep]["olean"]
        edges[dep] = digest(obj)
    msg = run([sdk/"bin/lean","-j1","-DwarningAsError=true","-o",name+".olean",src.name])
    kernel = run([sdk/"bin/leanchecker","--verbose",name])
    lines = src.read_bytes().splitlines()
    checked[name] = dict(source=digest(src),olean=digest(src.with_suffix(".olean")),imports=edges,
                         lines=[len(lines),sum(bool(x.strip()) for x in lines)],compiler=msg,kernel=kernel)
def cone(name):
    found = set()
    def visit(n):
        if n in found: return
        found.add(n)
        row = checked[n]
        for dep in row.get("imports",row.get("facets",{})): visit(dep)
    visit(name)
    return found
def cost(name):
    found = cone(name)
    result = {}
    for category, names in [("research",found - production.keys()),("product",found & production.keys())]:
        lengths = [checked[n]["lines"] for n in names]
        result[category] = [len(names),sum(x[0] for x in lengths),sum(x[1] for x in lengths)]
    return result

projection = "54a8e33fed0348e41551f5101e2a365861150f75:research/production-cli-parity/verdef-cleanup/exclusive-slot-9e/emitted-slot/registered-name/project"
generator = run(["git", "-C", packet, "show", projection])
generated = out/"projection"
run(["sh","-c",generator,packet/"project",generated])
assert digest(generated/"StringReads.lean") == research["StringReads"]["source"]
for name in ("VersionNameSpan","VersionNameUse"):
    shutil.copyfile(generated/(name+".lean"),build/(name+".lean"))
for name in ("VersionNameSpan","VersionNameUse","WindowDemands","WindowElection","SameDemandReader"):
    compile_leaf(name)
for name in ("SlotMapped","SlotElection"): inherited(name)
costs = {n:cost(n) for n in ("SlotMapped","WindowDemands","SlotElection","WindowElection","SameDemandReader")}
for name in ("SlotMapped","SlotElection"):
    assert costs[name] == ref["cost"][name]
for a,b in (("SlotMapped","WindowDemands"),("SlotElection","WindowElection")):
    assert cone(a) & production.keys() == cone(b) & production.keys()
new = dict(authority=revision,sdk=sdk_version,modules=checked,cost=costs)
(out/"bindings.json.gz").write_bytes(gzip.compress(json.dumps(new,sort_keys=True).encode(),mtime=0))
(out/"cost.json").write_text(json.dumps(costs,indent=2)+"\n")
print(json.dumps(costs))
