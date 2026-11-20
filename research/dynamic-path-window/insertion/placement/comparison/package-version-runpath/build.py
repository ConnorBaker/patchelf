"""Rebuild the elected, hash-pinned source closure; optional verified eager parent."""
import argparse, gzip, hashlib, json, os, shutil, subprocess
from pathlib import Path
from graphlib import TopologicalSorter
arg = argparse.ArgumentParser(description=__doc__)
for key in ["repo", "lake", "mathlib", "out"]:
    arg.add_argument("--"+key, required=True, type=Path)
arg.add_argument("--eager-sources", type=Path)
arg.add_argument("--imports", type=Path, help="Optional previously verified eager artifact directory")
a = arg.parse_args()
here = Path(__file__).resolve().parent
out = a.out.resolve()
out.mkdir(parents=True, exist_ok=False)
repo = a.repo.resolve()
base = repo/"research/dynamic-path-window/insertion/placement/comparison"
if a.eager_sources:
    eager = a.eager_sources.resolve()
else:
    subprocess.run(["python3", base/"eager-versym-retention/build.py","--repo",repo,
                    "--mathlib",a.mathlib,"--lake",a.lake,"--out",out/"parent","--prepare-only"],check=True)
    eager = out/"parent/sources"
graph = json.loads((here/"sources.json").read_text())["modules"]
old = json.loads(gzip.decompress((base/"eager-versym-retention/compiler-dependencies.json.gz").read_bytes()))
src = out/"source"
obj = out/"imports"
src.mkdir()
obj.mkdir()
env = dict(os.environ,LEAN_PATH=str(obj))
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def invoke(*args):
    return subprocess.run([a.lake.resolve(),"env","lean",*args],env=env,cwd=a.mathlib,
                          capture_output=True,text=True,check=True)
records = {}
for name in TopologicalSorter({n:r['deps'] for n,r in graph.items()}).static_order():
    row = graph[name]
    loc = row["file"]
    file = (eager/(name+".lean") if loc=="eager" else base/loc if loc.startswith("useful-public-insertion/")
            else here/loc)
    assert sha(file)==row["sha256"],name
    target = src/(name+".lean")
    shutil.copyfile(file,target)
    artifact = obj/(name+".olean")
    parent = a.imports.resolve()/artifact.name if a.imports else None
    reuse = (loc=="eager" and parent and parent.exists() and sha(parent)==old[name]["artifact_sha256"]
             and all(records[n]["shared"] for n in row["deps"]))
    if reuse:
        artifact.symlink_to(parent)
    else:
        built = invoke("-DwarningAsError=true","-DmaxHeartbeats=200000","-R",src,"-o",artifact,target)
        assert "warning:" not in built.stdout+built.stderr
    deps = [Path(f) for f in invoke("--deps","-R",src,target).stdout.splitlines()]
    project = {p.stem:sha(p) for p in deps if p.parent==obj}
    assert set(project)==set(row["deps"]), (name,project,row["deps"])
    records[name] = {"shared":bool(reuse),"source":sha(target),"artifact":sha(artifact),"project_imports":project}
(out/"compiled.json").write_text(json.dumps(records,indent=2)+"\n")
