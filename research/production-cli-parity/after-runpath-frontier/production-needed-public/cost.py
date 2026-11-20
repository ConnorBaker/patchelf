"""Compute each source-pinned caller's complete repository Lean import cone, including meta imports."""
import argparse
import json
import re
import subprocess
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("repository", type=Path)
cli.add_argument("revisions", nargs="+")
a = cli.parse_args()
here = Path(__file__).resolve().parent
pins = json.loads((here/"source-pins.json").read_text())

def show(commit, path):
    return subprocess.check_output(["git","-C",a.repository,"show",commit+":"+path])

def dependencies(data):
    for line in re.findall(rb"^(?:(?:private|public|meta) )*import (.+)$",data,re.M):
        yield from (name for name in line.decode().split("--",1)[0].split() if name != "all")

def size(data):
    lines = [ln for value in data.values() for ln in value.splitlines()]
    return dict(files=len(data),physical=len(lines),nonblank=sum(bool(ln.strip()) for ln in lines))

research = {n:show(p["revision"],p["path"]) if "revision" in p else (here/p["path"]).read_bytes()
            for n,p in pins.items()}
report = {}
for revision in a.revisions:
    production = {}
    pending = [n for value in research.values() for n in dependencies(value) if n.startswith("Patchelf.")]
    while pending:
        name = pending.pop()
        if name in production:
            continue
        data = production[name] = show(revision,"lean/"+name.replace(".","/")+".lean")
        pending += [n for n in dependencies(data) if n.startswith("Patchelf.")]
    report[revision] = dict(production=size(production),research=size(research),union=size(production|research))
report["this_package"] = size({n:b for n,b in research.items() if "revision" not in pins[n]})
report["validation_and_prior_sources"] = size({n:b for n,b in research.items() if "revision" in pins[n]})
report["witness_runner"] = size({"WitnessRun":(here/"WitnessRun.lean").read_bytes()})
print(json.dumps(report,indent=2))
