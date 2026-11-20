"""Assemble the exact sources and use the existing ancestry-checked research builder."""
import argparse
import gzip
import hashlib
import json
from contextlib import ExitStack
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
for name in ["lake", "mathlib", "out"]:
    p.add_argument("--" + name, required=True, type=Path)
p.add_argument("--repo", type=Path, default=next(d for d in here.parents if (d / "research").is_dir()))
p.add_argument("--catalogue", type=Path, default=here / "build.json")
p.add_argument("--parent-result", type=Path)
p.add_argument("--parent-olean", type=Path)
args = p.parse_args()
if bool(args.parent_result) != bool(args.parent_olean):
    p.error("supply both consistent parent arguments together")
repo = args.repo.resolve()
plan = json.loads(args.catalogue.read_text())
catalogue = plan["membership"]
package_root = next(d for d in here.parents if (d / "research").is_dir())
with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
    stage = Path(tmp)
    primary = stage / "primary"
    primary.mkdir()
    archives, modules = {}, {}
    for name, row in catalogue.items():
        if "archive" in row:
            archive = row["archive"]
            if archive not in archives:
                archives[archive] = stack.enter_context(tarfile.open(repo / archive))
            data = archives[archive].extractfile(row["member"]).read()
        elif name == "RunpathChoice" and args.catalogue.resolve() == here / "build.json":
            data = gzip.decompress((here / "history/c1bac32-RunpathChoice.lean.gz").read_bytes())
        else:
            tracked = package_root / row["file"]
            data = (tracked if tracked.is_file() else repo / row["file"]).read_bytes()
        if hashlib.sha256(data).hexdigest() != row["source"]:
            raise ValueError(f"source hash mismatch for {name}")
        filename = name + ".lean"
        (primary / filename).write_bytes(data)
        modules[name] = dict(file=filename, sha256=row["source"], dependencies=row["dependencies"])
    (primary / "manifest.json").write_text(json.dumps(dict(roots=plan.get("roots", ["RunpathChoiceMain"]), modules=modules)))
    sibling = repo / Path(catalogue["RunpathChoice"]["file"]).parent.parent / "runtime-newtext"
    for filename in ["build.py", "compile-leaf.py"]:
        shutil.copyfile(sibling / filename, stage / filename)
    command = [sys.executable, str(stage / "build.py"), "--lake", str(args.lake.resolve()),
               "--mathlib", str(args.mathlib.resolve()), "--out", str(args.out.resolve())]
    if args.parent_result:
        command += ["--parent-result", str(args.parent_result.resolve()), "--parent-olean", str(args.parent_olean.resolve())]
    subprocess.run(command, check=True)
