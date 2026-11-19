"""Reproduce the Git source import cones at the pre-integration checkpoint."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

REV = "e01fc4bbf77d6f72789e6e7f450abf835fbf75c8"
PREFIX = "research/production-cli-parity/path-insertion/"
SEARCH = [PREFIX, "research/production-cli-parity/output-action/",
          "research/dynamic-path-window/insertion/placement/comparison/production-removal/"]
ROOTS = {
    "production_command": ["Patchelf.Main"],
    "class_writer": ["Patchelf.Elf.ClassPlacement"],
    "original_stage_and_both_readers": ["Assembly"],
    "metadata_source_witness": ["StageWitness"],
    "conditional_literal_command": ["LiteralOutput"],
    "native_table_admission_and_payload": ["TableAdmission", "RowPayload"],
    "frozen_union": ["Patchelf.Main", "Assembly", "LiteralOutput", "TableAdmission",
                     "RowPayload", "StageWitness"],
}
IMPORT = re.compile(r"(?:(?:public|private|meta) )*import (?:all )?([A-Za-z_][\w.]*)(?:\s*--.*)?\s*")
START = re.compile(r"\s*(?:(?:public|private|meta) )*import\b")

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parent)
parser.add_argument("--out", type=Path)
args = parser.parse_args()

def git(*cmd):
    return subprocess.check_output(["git", "-C", args.repo, *cmd]).decode()

files = git("ls-tree", "--full-tree", "-r", "--name-only", REV).splitlines()
candidates = {}
for path in files:
    if path.endswith(".lean"):
        if path.startswith("lean/Patchelf"):
            name = path[5:-5].replace("/", ".")
        elif any(path.startswith(prefix) for prefix in SEARCH):
            name = Path(path).stem
        else:
            continue
        candidates.setdefault(name, []).append(path)
candidates["Ordered"] = [PREFIX + "ordered/Ordered.lean"]
external = set()
missing = set()
records = {}

def visit(name):
    if name in records:
        return
    paths = candidates[name]
    if len(paths) != 1:
        raise ValueError((name, paths))
    path = paths[0]
    source = git("show", f"{REV}:{path}")
    blob = hashlib.sha256(source.encode()).hexdigest()
    if name == "Ordered":
        # The original production schema is kept. The isolated group trial instead
        # starts from a patched schema, so the established build substitutes this import.
        source = source.replace("import Patchelf.Elf.ClassPlacement\n", "import OriginalFields\n", 1)
        assert hashlib.sha256(source.encode()).hexdigest() == "dfc891e04b5e5d1a1f2ea64fad583678d741dedb4792742c4b8bd1ddd4d2aee5"
    deps = []
    for line in source.splitlines():
        if START.match(line):
            match = IMPORT.fullmatch(line)
            if not match:
                raise ValueError((name, line))
            dep = match[1]
            if dep in candidates:
                deps.append(dep)
            elif dep.split(".")[0] in {"Init", "Lean", "Std", "Cli", "Lake"}:
                external.add(dep)
            else:
                missing.add(dep)
                deps.append(dep)
    records[name] = dict(path=path, blob_sha256=blob, source_sha256=hashlib.sha256(source.encode()).hexdigest(),
                         physical=len(source.splitlines()), nonblank=sum(bool(s.strip()) for s in source.splitlines()),
                         imports=deps)
    for dep in deps:
        if dep not in missing:
            visit(dep)

def closure(roots):
    selected = set()
    def include(name):
        if name not in selected:
            selected.add(name)
            if name in missing:
                return
            visit(name)
            for dep in records[name]["imports"]:
                include(dep)
    for root in roots:
        include(root)
    return sorted(selected)

def count(modules):
    return dict(modules=len(modules), physical=sum(records[m]["physical"] for m in modules),
                nonblank=sum(records[m]["nonblank"] for m in modules))

groups = {}
for label, roots in ROOTS.items():
    selected = closure(roots)
    unresolved = sorted(missing.intersection(selected))
    if unresolved:
        groups[label] = dict(roots=roots, status="incomplete", missing=unresolved)
        continue
    groups[label] = dict(roots=roots, status="complete", selected=selected, total=count(selected),
                         production=count([m for m in selected if m.startswith("Patchelf.")]),
                         research=count([m for m in selected if not m.startswith("Patchelf.")]))
report = json.dumps(dict(revision=REV, external=sorted(external), groups=groups, sources=records),
                    sort_keys=True, indent=2) + "\n"
if args.out:
    args.out.write_text(report)
else:
    print(report, end="")
