"""Compile the public conflict proof against the selected production and SDK."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for name in ("production", "sdk", "out"):
    parser.add_argument("--" + name, type=Path, required=True)
args = parser.parse_args()
here = Path(__file__).resolve().parent
production, sdk, out = (x.resolve() for x in (args.production, args.sdk, args.out))
out.mkdir()
def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args])
version = git(production, "rev-parse", "HEAD").decode().strip()
assert version in {"e133987c39a2f373a86eb082dd47fa7f87285bd6", "4632802d23449d8d78ab61face66d1e077da5ae4", "9796eb3df7ea874e93b056363d0a923040bc7790","744d274af14e705741beb2afd36f7cc0ef3ad256","5bcfa3e0b3304286a989951f8756667a4bc543fa"}
assert not git(production, "status", "--porcelain", "--untracked-files=no")
research = Path(git(here, "rev-parse", "--show-toplevel").decode().strip())
note = "research/production-cli-parity/foreign-stored-needed/dormant-cache/NoteMemoryView.lean"
(out / "NoteMemoryView.lean").write_bytes(git(research, "show", "HEAD:" + note))
def patch(name, diff):
    subprocess.run(["patch", "--batch", name + ".lean", diff], cwd=out, check=True)
patch("NoteMemoryView", here.parent.parent / "NoteMemoryView.patch")
for file in here.glob("*.lean"):
    shutil.copyfile(file, out / file.name)
if version.startswith("e133987c"):
    for diff in sorted(here.glob("e133-*.patch")):
        patch(diff.stem.removeprefix("e133-"), diff)
if version.startswith(("744d274a","5bcfa3e0")):
    patch("PublicCommand", here / "744-PublicCommand.patch")
if version.startswith(("9796eb3d","744d274a","5bcfa3e0")):
    patch("LayoutParsed", here / "979-LayoutParsed.patch")
lake = production / "lean/.lake"
env = dict(os.environ, PATH=str(sdk / "bin") + os.pathsep + os.environ["PATH"],
           LEAN_PATH=os.pathsep.join(map(str, (out, lake/"build/lib/lean", lake/"packages/Cli/.lake/build/lib/lean"))))
def run(*cmd):
    result = subprocess.run(cmd, cwd=out, env=env, text=True, capture_output=True)
    print(result.stdout, end="", flush=True)
    if result.returncode:
        raise RuntimeError(result.stderr + result.stdout)
    return result.stdout.strip()
def sha(name):
    return hashlib.sha256((out / name).read_bytes()).hexdigest()
receipt = {"production":version,"sdk":run("lean","--version"),"modules":{}}
modules = ["NoteMemoryView","TypedData","LayoutValue","LayoutParsed","BytesAt","Observed","Retained",
           "Stepped","SourceDomain","Elected","Origin","OrigDomain","Inhabited","PublicCommand"]
endpoints = ["Inhabited","PublicCommand"]
if version.startswith(("744d274a","5bcfa3e0")):
    foreign = "research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/two-public/sources/ForeignOutput.lean"
    (out / "ForeignOutput.lean").write_bytes(git(research, "show", "HEAD:" + foreign))
    for topic in ("kernel","flags"):
        for file in (here / topic).glob("*.lean"):
            shutil.copyfile(file, out / file.name)
    modules += ["ReadWindow","Fields","HeaderProjection","TableProjection","OwnRows","OwnInterpreter",
                "ForeignOutput","FlagStep","FlagActionsProof","StrictSource","FlagPublish","NativeFile"]
    endpoints += ["OwnInterpreter","NativeFile"]
for mod in modules:
    name, artifact = mod+".lean", mod+".olean"
    msg = run("lean", "-j1", "-DwarningAsError=true", "-DmaxHeartbeats=200000", "-o", artifact, name)
    receipt["modules"][mod] = {"source":sha(name),"artifact":sha(artifact),"lines":len((out/name).read_bytes().splitlines()),"message":msg}
for mod in endpoints:
    run("leanchecker",mod)
(out / "result.json").write_text(json.dumps(receipt, indent=2)+"\n")
