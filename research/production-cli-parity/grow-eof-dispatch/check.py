"""Compare a built production parent with its proof-only successor."""
import argparse
from collections import Counter
from functools import cache
import hashlib
import json
from pathlib import Path
import re
import subprocess


@cache
def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])


def costs(paths):
    rows = [line for path in paths for line in path.read_bytes().splitlines()]
    return {"physical": len(rows), "nonblank": sum(bool(line.strip()) for line in rows)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def setup_files(root):
    return {record["name"]: record for path in (root / ".lake/build/ir").rglob("*.setup.json")
            if (record := json.loads(path.read_text()))["name"].startswith("Patchelf")}


def check(args):
    old, new = args.parent_lean.resolve(), args.successor_lean.resolve()
    parent = git(args.repo, "rev-parse", args.successor + "^").decode().strip()
    successor = git(args.repo, "rev-parse", args.successor).decode().strip()
    change = "Patchelf/Elf/GrowEOF.lean"
    require(git(args.repo, "diff", "--name-only", parent, successor).decode().splitlines()
            == ["lean/" + change], "unexpected changed file")
    paths = [name[5:] for name in git(args.repo, "ls-tree", "-r", "--name-only", successor, "lean")
             .decode().splitlines() if name.endswith(".lean")]
    for root, revision in ((old, parent), (new, successor)):
        for name in paths:
            require((root / name).read_bytes() == git(args.repo, "show", revision + ":lean/" + name),
                    f"source mismatch {revision} {name}")

    before, after = setup_files(old), setup_files(new)
    module = "Patchelf.Elf.GrowEOF"
    changed = {name for name, cfg in after.items() if module in cfg["importArts"]} | {module}
    sources = {".".join(Path(name).with_suffix("").parts): new / name for name in paths}
    imported = re.compile(r"^\s*(?:(?:private|public|meta)\s+)*import\s+(?:all\s+)?([\w. ]+)")
    direct = {name: {word for line in path.read_text().splitlines()
                     if (match := imported.match(line.split("--")[0]))
                     for word in match[1].split() if word in sources}
              for name, path in sources.items()}
    reverse = {module}
    while True:
        expanded = reverse | {name for name, deps in direct.items() if deps & reverse}
        if expanded == reverse:
            break
        reverse = expanded
    require({name for name in reverse if name.startswith("Patchelf")} == changed,
            "compiled imports differ from reverse source closure")
    build_log = args.log.read_text()
    compiled = set(re.findall(r"Built (Patchelf(?:\.\w+)*) \(", build_log))
    require(changed <= compiled and "Build completed successfully" in build_log,
            f"missing fresh reverse modules: {changed - compiled}")
    counts = Counter()
    for name, cfg in after.items():
        for dep, bindings in cfg["importArts"].items():
            if dep not in after:
                continue
            require(name in changed or dep not in changed, f"stale {name} → {dep}")
            for value in bindings:
                path = Path(value)
                rel = Path(*dep.split(".")[:-1]) / path.name
                current = new / ".lake/build/lib/lean" / rel
                require(digest(path) == digest(current), f"binding mismatch {name} → {dep}")
                if name in compiled:
                    require(path == current, f"foreign fresh binding {name} → {dep}")
                    counts["fresh"] += 1
                else:
                    original = before[name]["importArts"][dep]
                    require(value in original and digest(current) == digest(old / ".lake/build/lib/lean" / rel),
                            f"inherited binding mismatch {name} → {dep}")
                    counts["inherited"] += 1
    parent_record = None
    if args.parent_records:
        records = args.parent_records
        source_record = json.loads((records / "compilation-inputs.json").read_text())
        compiled_record = json.loads((records / "compiled-bindings.json").read_text())
        binding_record = json.loads((records / "actual-compile-bindings.json").read_text())
        require(source_record["head"] == parent, "wrong established parent revision")
        require(not binding_record["mismatches"], "parent reported mismatches")
        for name, entry in source_record["modules"].items():
            path = old.joinpath(*name.split(".")).with_suffix(".lean")
            require(digest(path) == entry["source_sha256"], f"parent source {name}")
        for entry in compiled_record:
            path = (old / ".lake/build/lib/lean").joinpath(*entry["module"].split(".")).with_suffix(".olean")
            require(digest(path) == entry["sha256"], f"parent artifact {entry['module']}")
        original = 0
        for cfg in before.values():
            for dep, bindings in cfg["importArts"].items():
                if dep in before:
                    for value in bindings:
                        path = Path(value)
                        canonical = old / ".lake/build/lib/lean" / Path(*dep.split(".")[:-1]) / path.name
                        require(digest(path) == digest(canonical), f"original parent binding {cfg['name']} → {dep}")
                        original += 1
        old_counts = binding_record["counts"]
        require(original == old_counts["fresh_paths"] + old_counts["inherited_original_paths"]
                and old_counts["inherited_original_missing"] == 0, "parent binding coverage")
        parent_record = {"originalProjectBindingsRehashed": original,
                         "manifests": {name: digest(records / name) for name in
                                       ("compilation-inputs.json", "compiled-bindings.json", "actual-compile-bindings.json")}}
    binary = Path(".lake/build/bin/patchelf")
    require(digest(old / binary) == digest(new / binary), "executables differ")
    c = Path(".lake/build/ir/Patchelf/Elf/GrowEOF.c")
    keep, removed, depth = [], [], 0
    for line in (old / c).read_text().splitlines(keepends=True):
        if not depth and line.startswith("LEAN_EXPORT ") and re.search(
                r"_growEOFWith_match__(?:1|7)_splitter(?:___redArg)?\(", line):
            removed.append(line)
            depth = line.count("{") - line.count("}")
        elif depth:
            depth += line.count("{") - line.count("}")
        else:
            keep.append(line)
    require(len(removed) == 8 and not depth and "".join(keep) == (new / c).read_text(),
            "generated C differs outside four splitter definitions and declarations")
    return {"parent": parent, "successor": successor, "executableSha256": digest(new / binary),
            "establishedParent": parent_record, "allTrackedLeanFiles": len(paths), "allTrackedLeanSource":
                [costs(root / name for name in paths) for root in (old, new)],
            "growEOF": [costs([root / change]) for root in (old, new)],
            "extraReverseSourceCallers": sorted(reverse - changed),
            "projectModuleSetups": len(after), "freshReverseModules": sorted(changed),
            "actualProjectImportFacetBindings": dict(counts),
            "growEOFGeneratedCBytes": [(root / c).stat().st_size for root in (old, new)]}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(__doc__)
    for opt in ("repo", "parent-lean", "successor-lean", "log"):
        cli.add_argument("--" + opt, type=Path, required=True)
    cli.add_argument("--parent-records", type=Path)
    cli.add_argument("--successor", required=True)
    print(json.dumps(check(cli.parse_args()), indent=2))
