"""Check the frozen production source, compile the complete research cone and replay its inputs."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile

p = argparse.ArgumentParser()
p.add_argument("production", type=Path, help="built d025618e checkout's lean directory")
p.add_argument("sdk", type=Path, help="Lean 4.29.1 SDK directory")
p.add_argument("fresh", type=Path, help="new working directory")
p.add_argument("--jobs", type=int, default=1)
p.add_argument("--editor",type=Path,help="optional exact normal d025 executable")
args = p.parse_args()
here = Path(__file__).resolve().parent
prod, sdk, work = map(Path.resolve, (args.production, args.sdk, args.fresh))
work.mkdir(parents=True, exist_ok=False)
registry = json.loads(gzip.decompress((here / "bindings.json.gz").read_bytes()))
cases = json.loads((here / "cases.json").read_text())
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
if digest(sdk / "bin/lean") != registry["sdk"]:
    raise SystemExit("compiler digest differs")
for archive, dest in [("sources.tar.gz", "src"), ("../fixed-source/inputs.tar.xz", "inputs"),("four-path-inputs.tar.xz","inputs")]:
    with tarfile.open(here / archive) as files:
        files.extractall(work / dest, filter="data")
lib = work / "lib"
lib.mkdir()
for name, row in registry["modules"].items():
    if row["owner"] == "research":
        source = work / "src" / (name + ".lean")
    else:
        root = prod if row["owner"] == "production" else prod / ".lake/packages/Cli"
        source = root / (name + ".lean")
        origin = root / ".lake/build/lib/lean"
        for suffix in [".olean", ".olean.private", ".olean.server", ".ir"]:
            entry = origin / (name + suffix)
            if entry.exists():
                if suffix == ".olean" and digest(entry) != row["artifact"]:
                    raise SystemExit("production module artifact differs: " + name)
                output = lib / (name + suffix)
                output.parent.mkdir(parents=True, exist_ok=True)
                output.symlink_to(entry)
    if digest(source) != row["source"]:
        raise SystemExit("source digest differs: " + name)
env = os.environ | {"PATH": str(sdk/"bin")+os.pathsep+os.environ["PATH"], "LEAN_PATH": str(lib)}
def run(*argv, **kwargs):
    return subprocess.run(argv, env=env, cwd=work/"src", check=True, **kwargs)
def compile_one(m):
    row = registry["modules"][m]
    source = work/"src"/(m+".lean")
    deps = run(sdk/"bin/lean", "--deps", source, capture_output=True, text=True).stdout.splitlines()
    checked = []
    for loc in map(Path, deps):
        is_sdk = loc.is_relative_to(sdk/"lib/lean")
        base = sdk/"lib/lean" if is_sdk else lib
        checked.append([str(loc.relative_to(base).with_suffix("")),is_sdk,digest(loc)])
    if checked != row["edges"]:
        raise SystemExit("input artifact or import order differs: "+m)
    out = lib/(m+".olean")
    out.parent.mkdir(parents=True,exist_ok=True)
    run(sdk/"bin/lean","-DwarningAsError=true","--root",work/"src","-o",out,source)
    if digest(out) != row["artifact"]:
        raise SystemExit("compiled certificate differs: "+m)
from concurrent.futures import ThreadPoolExecutor
pending = set(registry["order"])
with ThreadPoolExecutor(args.jobs) as queue:
    while pending:
        ready = sorted(m for m in pending if not pending.intersection(registry["modules"][m]["imports"]))
        if not ready:
            raise SystemExit("dependency cycle")
        list(queue.map(compile_one,ready))
        pending.difference_update(ready)
run(sdk/"bin/leanchecker","SourceRoleRemoval")
inputs = [work/"inputs"/r["file"] for r in cases]
for r, path in zip(cases,inputs):
    if digest(path) != r["source"]:
        raise SystemExit("fixture digest differs: "+r["file"])
report = run(sdk/"bin/lean","--run",work/"src/RoleRemovalCases.lean",work/"outputs",*inputs,capture_output=True,text=True)
lines = report.stdout.splitlines()
if len(lines) != len(cases):
    raise SystemExit("wrong number of answers")
for i,(line,row) in enumerate(zip(lines,cases)):
    number, path, decision, *actual = line.split("\t")
    if (number,path,decision,actual) != (str(i),str(inputs[i]),row["sourceDecision"],row["observed"]):
        raise SystemExit("different decision/interpretation: "+row["file"])
    for role,expected in row["emitted"].items():
        op=work/"outputs"/(str(i)+"-"+role)
        if (digest(op) if op.exists() else None) != expected:
            raise SystemExit("different emitted bytes: "+row["file"]+" "+role)
    if args.editor:
        editor=args.editor.resolve()
        if digest(editor) != json.loads((here/"native.json").read_text())["editor"]:
            raise SystemExit("editor hash differs")
        dest=work/"outputs"/(str(i)+"-ordinary")
        r=subprocess.run([editor,"--remove-rpath","--output",dest,inputs[i]],capture_output=True)
        observed=dict(exit=r.returncode,stdout=r.stdout.hex(),stderr=r.stderr.hex(),out=digest(dest) if dest.exists() else None)
        if observed!=row["ordinary"]: raise SystemExit("different normal command: "+row["file"])
print(f'{len(registry["order"])} research modules, one replayed kernel, {len(cases)} source cases passed')
