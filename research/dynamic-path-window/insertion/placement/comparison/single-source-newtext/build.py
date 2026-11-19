"""Assemble a verified subset of the frozen sources and invoke the shared checked builder."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
baseline = here.parent / "runtime-newtext"
plan = json.loads((here / "manifest.json").read_text())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lake", required=True, type=Path)
parser.add_argument("--mathlib", required=True, type=Path)
parser.add_argument("--out", default=here / "build", type=Path)
parser.add_argument("--group", choices=[*plan["groups"], "all"], default="command")
parser.add_argument("--parent-result", type=Path)
parser.add_argument("--parent-olean", type=Path)
opts = parser.parse_args()
if bool(opts.parent_result) != bool(opts.parent_olean):
    parser.error("--parent-result and --parent-olean are used together")
groups = plan["groups"]
roots = sum(groups.values(), []) if opts.group == "all" else groups[opts.group]
selected = {}

def visit(name):
    if name in selected:
        return
    row = plan["modules"][name]
    for dependency in row["imports"]:
        visit(dependency)
    selected[name] = row

for root in roots:
    visit(root)

with tempfile.TemporaryDirectory() as scratch:
    stage = Path(scratch)
    primary = stage / "primary"
    primary.mkdir()
    sources = {}
    for name, row in selected.items():
        if "archive" in row:
            with tarfile.open(here / row["archive"]) as archive:
                data = archive.extractfile(row["member"]).read()
        elif (here / row["file"]).is_file():
            data = (here / row["file"]).read_bytes()
        elif "git_source" in row:
            data = subprocess.check_output(["git", "-C", str(here), "show", row["git_source"]])
        else:
            raise FileNotFoundError(here / row["file"])
        if hashlib.sha256(data).hexdigest() != row["sha256"]:
            raise ValueError(f"unexpected source for {name}")
        filename = f"{name}.lean"
        (primary / filename).write_bytes(data)
        sources[name] = {"file": filename, "sha256": row["sha256"], "dependencies": row["imports"]}
    (primary / "manifest.json").write_text(json.dumps({"modules": sources, "roots": roots}))
    for script in ["build.py", "compile-leaf.py"]:
        shutil.copy2(baseline / script, stage / script)
    command = [sys.executable, str(stage / "build.py"), "--lake", str(opts.lake.resolve()),
               "--mathlib", str(opts.mathlib.resolve()), "--out", str(opts.out.resolve())]
    if opts.parent_result:
        result = json.loads(opts.parent_result.read_text())
        records = result["sources"] if "sources" in result else result["modules"]
        parent = stage / "parent.json"
        parent.write_text(json.dumps({"sources": records}))
        command.extend(["--parent-result", str(parent), "--parent-olean", str(opts.parent_olean.resolve())])
    subprocess.run(command, check=True)
