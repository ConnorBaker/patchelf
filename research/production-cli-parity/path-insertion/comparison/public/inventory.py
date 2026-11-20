"""Count checked-in source and support files in the bounded operation and its two proof siblings."""
import argparse
import json
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--catalogue", type=Path, default=Path(__file__).with_name("verified-imports.json"))
parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parent)
args = parser.parse_args()
catalogue = json.loads(args.catalogue.read_text())
revision = catalogue["research_revision"]
scopes = ["research/production-cli-parity/path-insertion", "research/production-cli-parity/output-action",
          "research/dynamic-path-window/insertion/placement/comparison/production-removal"]
def git(*argv):
    return subprocess.check_output(["git", "-C", args.repo, *argv])
records = catalogue["modules"]
consumed = set()
def walk(n):
    if n not in consumed:
        consumed.add(n)
        for dep in records[n]["imports"]:
            walk(dep)
for root in ["Patchelf.Main", "NativePublic", "CertifiedWitness", "RetainedAtResult"]:
    walk(root)
used_paths = {records[n]["file"] for n in consumed}
built_paths = {r["file"] for r in records.values()}
groups = {}
files = {}
for scope in scopes:
    paths = git("ls-tree", "--full-tree", "-r", "--name-only", revision, "--", ":/" + scope).decode().splitlines()
    if not paths:
        raise ValueError(scope)
    for path in paths:
        ext = Path(path).suffix
        if ext == ".lean":
            group = "consumed_lean" if path in used_paths else "other_compiled_lean" if path in built_paths else "other_lean"
        elif ext in {".py", ".sh", ".c", ".patch"}:
            group = {"." + s:s for s in ["py","sh","c","patch"]}[ext]
        else:
            group = "documentation_data_or_assets"
        data = git("show", revision + ":" + path)
        row = dict(group=group, bytes=len(data))
        if group != "documentation_data_or_assets":
            row.update(physical=len(data.splitlines()), nonblank=sum(bool(line.strip()) for line in data.splitlines()))
        files[path] = row
        tally = groups.setdefault(group, {"files":0,"bytes":0})
        tally["files"] += 1
        for k in ["bytes", "physical", "nonblank"]:
            if k in row:
                tally[k] = tally.get(k, 0) + row[k]
print(json.dumps(dict(revision=revision, scopes=scopes, groups=groups, files=files),sort_keys=True,indent=2))
