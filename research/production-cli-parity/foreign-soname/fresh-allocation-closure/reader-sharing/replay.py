"""Build the shared observer on the verified 5a production package and replay the actual readers."""
import argparse
import gzip
import hashlib
import json
import os
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

here = Path(__file__).resolve().parent
base = here.parent / "joined-5a"
ap = argparse.ArgumentParser(description=__doc__)
for key in ("production", "sdk", "out", "parent", "fresh-cases", "stored-cases"):
    ap.add_argument("--"+key, type=lambda s: Path(s).resolve(), required=key in {"production","sdk","out"})
args = ap.parse_args()
nodes = json.loads(gzip.decompress((here/"combined-bindings.json.gz").read_bytes()))["nodes"]
old = json.loads(gzip.decompress((base/"bindings.json.gz").read_bytes()))["nodes"]
facets=json.loads(gzip.decompress((here/"facets.json.gz").read_bytes()))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
prod = args.production / "lean"
lib = prod / ".lake/build/lib/lean"
cli = prod / ".lake/packages/Cli"
clib = cli / ".lake/build/lib/lean"
lean = args.sdk / "bin/lean"
assert subprocess.check_output(["git","-C",args.production,"rev-parse","HEAD"],text=True).strip()=="5a9d5f6e8eea925ddaced6549e7dd75f4f1e4821"
assert subprocess.check_output(["git","-C",cli,"rev-parse","HEAD"],text=True).strip()=="7802da01beb530bf051ab657443f9cd9bc3e1a29"
assert "version 4.29.1," in subprocess.check_output([lean,"--version"],text=True)
args.out.mkdir()
stage = args.out/"proof"
obj = stage/"olean"
obj.mkdir(parents=True)
local = {m for m,v in nodes.items() if v["owner"]=="research"}
for m,v in nodes.items():
    if m in local: continue
    src, art = (cli,clib) if v["owner"]=="Cli" else (prod,lib)
    assert sha(src/(m+".lean"))==v["sha256"],m
    for ext,want in facets[m].items():
        assert sha(art/(m+ext))==want,(m,ext)
for p in lib.rglob("*"):
    rel=p.relative_to(lib);q=obj/rel
    if p.is_dir(): q.mkdir(exist_ok=True)
    elif not any(rel.as_posix().startswith(m+".") for m in local):q.symlink_to(p)

@cache
def reusable(m):
    return bool(args.parent and m in old and nodes[m]==old[m] and all(reusable(k) for k in nodes[m]["deps"]))

done=set()
with tarfile.open(here.parent/"sources.tar.gz") as archive:
    for m in local:
        rel=m+".lean"; candidate=here/"changed"/rel; previous=base/"sources"/rel
        data=candidate.read_bytes() if candidate.is_file() else previous.read_bytes() if previous.is_file() else archive.extractfile(rel).read()
        source=stage/rel;source.parent.mkdir(parents=True,exist_ok=True);source.write_bytes(data)
        assert sha(source)==nodes[m]["sha256"],m
        if reusable(m):
            f=args.parent/"olean"/(m+".olean")
            assert sha(f)==old[m]["artifact"] and sha(args.parent/rel)==old[m]["sha256"],m
            for ext,want in facets[m].items():
                facet=args.parent/"olean"/(m+ext)
                assert sha(facet)==want,(m,ext)
                (obj/(m+ext)).symlink_to(facet)
            done.add(m)
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,(obj,clib))))
flags=["-j1","-DwarningAsError=true","-DmaxHeartbeats=200000"]
def run(m):
    subprocess.run([lean,*flags,"-o",obj/(m+".olean"),stage/(m+".lean")],env=env,cwd=stage,check=True)
    for ext,want in facets[m].items():
        assert sha(obj/(m+ext))==want,(m,ext)
print(f"Unchanged research ancestors {len(done)}, fresh research modules {len(local-done)}",flush=True)
with ThreadPoolExecutor(max_workers=3) as pool:
    while todo:=local-done:
        ready=sorted(m for m in todo if (set(nodes[m]["deps"])&local)<=done)
        if not ready:raise RuntimeError("invalid graph")
        list(pool.map(run,ready));done.update(ready)
for name in ("FreshDomain","Audit"):
    src=here/(name+".lean")
    log=subprocess.check_output([lean,*flags,src],cwd=stage,env=env)
    (args.out/(name+".log")).write_bytes(log)
    assert log==(here/("domain.txt" if name=="FreshDomain" else "audit.txt")).read_bytes()
comparison = args.out/"comparison"
comparison.mkdir()
cmpenv = dict(env, LEAN_PATH=os.pathsep.join(map(str,(comparison,obj,clib))))
comparison_sources = json.loads((here/"cost.json").read_text())["logical_sources"]
lines = b""
for m in ("OldRoles","OldVersion","OldLinked","OldRelocs","OldPublic","RoleLaw","Sources","Equivalence","AllDomains"):
    f=comparison/(m+".lean")
    shutil.copy(here/"comparison"/f.name,f)
    assert sha(f)==comparison_sources[m]
    lines += subprocess.check_output([lean,*flags,"-o",comparison/(m+".olean"),f],cwd=comparison,env=cmpenv)
assert lines == (here/"comparison/axioms.txt").read_bytes()
report=args.out/"bindings.json.gz"
subprocess.run([sys.executable,here/"inventory.py",stage,args.production,args.sdk,report],check=True)
assert gzip.decompress(report.read_bytes())==gzip.decompress((here/"combined-bindings.json.gz").read_bytes())
if args.fresh_cases:
    output=subprocess.check_output([lean,*flags,here.parent/"EvalFresh.lean"],cwd=stage,
                                   env=dict(env,SONAME_CASES=str(args.fresh_cases)))
    assert output==(here/"fresh.tsv").read_bytes()
if args.stored_cases:
    src=stage/"VerifySoname.lean";shutil.copy(here/src.name,src)
    subprocess.run([lean,*flags,"-o",obj/"VerifySoname.olean",src],cwd=stage,env=env,check=True)
    output=subprocess.check_output([lean,*flags,here/"EvalCommand.lean"],cwd=stage,
                                   env=dict(env,SONAME_CASES=str(args.stored_cases)))
    assert output==(here/"stored.tsv").read_bytes()
