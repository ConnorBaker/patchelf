"""Extract normalized source and direct module bindings from the independent build receipts."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for name in ["parent", "research", "repo", "out", "sdk"]:
    parser.add_argument("--" + name, required=True, type=Path)
parser.add_argument("--revision", required=True)
args = parser.parse_args()
parent = args.parent.resolve()
research = args.research.resolve()
def load(path):
    return json.loads(path.read_bytes())
def digest(data):
    return hashlib.sha256(data).hexdigest()
def git(*argv):
    return subprocess.check_output(["git", "-C", args.repo, *argv])
revision = git("rev-parse", args.revision).decode().strip()
parent_report = load(parent / "parent-audit.json")
binding = load(research / "binding-audit.json")
assert binding["status"] == "pass"
assert digest((research / "built.json").read_bytes()) == binding["built_manifest_sha256"]
assert digest((parent / "parent-audit.json").read_bytes()) == binding["parent_audit_sha256"]
assert digest((research / "source-selection.json").read_bytes()) == binding["source_selection_sha256"]
assert parent_report["status"] == "pass"
records = {}
by_artifact = {}
build_lib = parent / "source/lean/.lake/build/lib/lean"
cli_base = parent / "source/lean/.lake/packages/Cli"
cli_lib = cli_base / ".lake/build/lib/lean"
files = git("ls-tree", "--full-tree", "-r", "--name-only", revision).decode().splitlines()
research_paths = [p for p in files if p.startswith("research/") and p.endswith(".lean")]

def add(name, record, artifact, group, location):
    assert name not in records and artifact not in by_artifact
    assert record["exit"] == 0 and record["warning_free"]
    src = Path(record["source"])
    data = src.read_bytes()
    assert digest(data) == record["source_sha256"], src
    if location and group in {"production", "research"}:
        source_from_git = git("show", revision + ":" + location)
        if name == "Ordered":
            assert source_from_git.startswith(b"import Patchelf.Elf.ClassPlacement\n")
            source_from_git = source_from_git.replace(b"import Patchelf.Elf.ClassPlacement\n",
                                                      b"import OriginalFields\n", 1)
        assert source_from_git == data, (name, location)
    records[name] = dict(group=group, file=location or src.name, source_sha256=digest(data),
                         physical=len(data.splitlines()), nonblank=sum(bool(x.strip()) for x in data.splitlines()))
    by_artifact[artifact.resolve()] = name
    return name, record

ordered = []
for item in parent_report["records"]:
    name = item["module"]
    entry = Path(item["record"])
    assert digest(entry.read_bytes()) == item["sha256"]
    record = load(entry)
    cli = name.split(".")[0] == "Cli"
    source = Path(record["source"])
    folder = cli_lib if cli else build_lib
    location = str(source.relative_to(cli_base if cli else parent / "source"))
    artifact = folder / (name.replace(".", "/") + ".olean")
    ordered.append(add(name, record, artifact, "external_cli" if cli else "production", location))

built = load(research / "built.json")
selection = load(research / "source-selection.json")["modules"]
for name, record in sorted(built.items()):
    assert selection[name]["sha256"] == record["source_sha256"]
    artifact = (research / "imports" / (name + ".olean")).resolve()
    assert digest(artifact.read_bytes()) == record["artifacts"][str(artifact)]
    matches = [p for p in research_paths if Path(p).stem == name and
               digest(git("show", revision + ":" + p)) == record["source_sha256"]]
    if name == "Ordered":
        matches = ["research/production-cli-parity/path-insertion/ordered/Ordered.lean"]
    if len(matches) > 1:
        supplied = selection[name]["origin"].get("path")
        assert supplied in matches, (name,matches)
        matches = [supplied]
    # Generated verifier-only roots may have no checked-in source. The count
    # program rejects any such source reachable from a public program or theorem.
    group = "research" if matches else "generated_verification"
    ordered.append(add(name, record, artifact, group, matches[0] if matches else None))

for name, record in ordered:
    dependencies = record["actual_dependencies"] if "actual_dependencies" in record else record["deps_artifacts"]
    local = []
    sdk = []
    for path, expected in dependencies.items():
        artifact = Path(path).resolve()
        assert artifact.suffix == ".olean" and digest(artifact.read_bytes()) == expected, (name,path)
        if artifact in by_artifact:
            local.append(by_artifact[artifact])
        else:
            sdk_lib = args.sdk.resolve() / "lib/lean"
            external = artifact.relative_to(sdk_lib).with_suffix("")
            sdk.append(".".join(external.parts))
    records[name]["imports"] = sorted(set(local))
    records[name]["sdk_imports"] = sorted(set(sdk))
    declaration = Path(record["source"]).read_text()
    declared = re.findall(r"^(?:(?:public|private|meta) )*import (?:all )?([^\s/-]+)", declaration, re.M)
    for dep in declared:
        assert dep in local or dep in sdk, (name, dep, local, sdk)

result = dict(production_revision=parent_report["production_commit"], cli_revision=parent_report["Cli_commit"],
              research_revision=revision, compiler_binding_audit_sha256=digest((research / "binding-audit.json").read_bytes()),
              parent_audit_sha256=binding["parent_audit_sha256"], modules=records)
args.out.write_text(json.dumps(result,sort_keys=True,indent=2) + "\n")
