"""Verify the frozen section-reader refactor against a built source-consistent parent."""
import argparse
from collections import Counter
from functools import cache
import hashlib
import json
from pathlib import Path
import re
import subprocess


@cache
def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])


def check(ok, message):
    if not ok:
        raise ValueError(message)


def check_builds(old, new, log, old_types, new_types):
    repo = new.parent
    head = git(repo, "rev-parse", "HEAD").decode().strip()
    parent = git(repo, "rev-parse", "HEAD^").decode().strip()
    changed = git(repo, "diff", "--name-only", parent, head, "--", "lean").decode().splitlines()
    seeds = {s[5:-5].replace("/", ".") for s in changed}
    map_case = seeds == {"Patchelf.Elf.GrowEOF", "Patchelf.Elf.Encoder"}
    check(map_case or seeds == {"Patchelf.Elf.GrowEOF", "Patchelf.Elf.LayoutEngine"}, changed)
    inputs = [p[5:] for p in git(repo, "ls-tree", "-r", "--name-only", head, "lean").decode().splitlines()
              if p.endswith((".lean", ".c")) or p in ("lean/lean-toolchain", "lean/lake-manifest.json")]
    sizes, setups = {}, []
    for root, rev in [(old, parent), (new, head)]:
        totals = Counter()
        for name in inputs:
            data = (root / name).read_bytes()
            check(data == git(repo, "show", rev + ":lean/" + name), rev + ":" + name)
            if name.endswith(".lean"):
                totals.update(files=1, physical=len(data.splitlines()),
                              nonblank=sum(bool(i.strip()) for i in data.splitlines()))
        sizes[rev] = dict(totals)
        setups.append({s["name"]: s["importArts"] for p in (root/".lake/build/ir").rglob("*.setup.json")
                       if (s := json.loads(p.read_text()))["name"].startswith("Patchelf")})
    p0, p1 = setups
    check(set(p0) == set(p1), "compiler module set changed")
    reverse = {name for name, deps in p1.items() if seeds & (set(deps) | {name})}
    completed = set(re.findall(r"Built (Patchelf(?:\.\w+)*) \(", log.read_text()))
    check(reverse <= completed and "Build completed successfully" in log.read_text(), reverse - completed)
    direct = {}
    for name in inputs:
        if name.endswith(".lean"):
            mod = name[:-5].replace("/", ".")
            direct[mod] = {d for l in (new/name).read_text().splitlines()
                           if (m := re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w. ]+)", l))
                           for d in m[1].split()}
    expected = set(seeds)
    while (more := expected | {n for n, ds in direct.items() if ds & expected}) != expected:
        expected = more
    check(expected - reverse == {"AxiomCheck", "tests.GrowEOFStale"}, expected ^ reverse)
    counts = {}
    for root, original, stage in [(old, p0, "parent"), (new, p1, "successor")]:
        totals = Counter()
        for name, deps in original.items():
            for dep, paths in deps.items():
                for value in paths:
                    path = Path(value)
                    lib = root / (".lake/packages/Cli/.lake/build/lib/lean" if dep.startswith("Cli.") else ".lake/build/lib/lean")
                    current = lib.joinpath(*dep.split(".")[:-1], path.name)
                    check(sha(path) == sha(current), f"wrong original binding {name}→{dep}")
                    if stage == "successor":
                        if name in reverse:
                            check(path == current, f"foreign fresh path {name}→{dep}")
                        else:
                            check(value in p0[name][dep] and dep not in reverse, f"invalid inherited {name}→{dep}")
                    totals["Cli" if dep.startswith("Cli.") else "project"] += 1
                    totals["reverseImporter" if name in reverse else "unaffectedImporter"] += 1
        counts[stage] = dict(totals)
    def read_types(path):
        return {r["name"]: r for r in json.loads(path.read_text())}
    t0, t1 = read_types(old_types), read_types(new_types)
    surviving = t0.keys() & t1.keys()
    removed = t0.keys() - t1.keys()
    check(all(t0[n]["private"] for n in removed), "removed exported type")
    check(all(t0[n][k] == t1[n][k] for n in surviving for k in ("levels", "type")), "changed type")
    check(all(set(t["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for t in t1.values()), "axioms")
    ir = Path(".lake/build/ir")
    differences = []
    for path in sorted((new/ir).rglob("*.c")):
        rel = path.relative_to(new)
        if sha(old/rel) != sha(path):
            differences.append(rel.stem)
            if map_case:
                continue
            def strip(file):
                keep, names, depth = [], set(), 0
                for line in file.read_text().splitlines(keepends=True):
                    match = re.search(r"_ElfFile_((?:findIdxByName|shstrtab|dynamic|dynsym|dynstr)_match__1_splitter(?:___redArg)?)\(", line)
                    if not depth and line.startswith("LEAN_EXPORT ") and match:
                        names.add(match[1])
                        depth = line.count("{") - line.count("}")
                    elif depth:
                        depth += line.count("{") - line.count("}")
                    else:
                        keep.append(line)
                check(not depth, file)
                return "".join(keep), names
            left, _ = strip(old/rel)
            right, _ = strip(path)
            check(left == right, "different C outside private generated splitters: "+str(rel))
    check(set(differences) == ({"GrowEOF"} if map_case else {"GrowEOF", "LayoutEngine"}), differences)
    binary = Path(".lake/build/bin/patchelf")
    check(sha(old/binary) == sha(new/binary), "linked executables differ")
    return dict(parent=parent, source=head, checkedTrackedInputs=len(inputs), allLean=sizes,
                setups=len(p1), reverse=sorted(reverse), extraSourceCallers=sorted(expected-reverse),
                actualBindings=counts, exportedTypesUnchanged=sum(not t["private"] for t in t0.values()),
                allOriginal=len(t0), allSuccessor=len(t1), removedPrivate=sorted(removed),
                typeInventorySha256=[sha(old_types), sha(new_types)], generatedCChanged=differences,
                executableSha256=sha(new/binary))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("parent", "successor", "build-log", "parent-types", "successor-types"):
        parser.add_argument("--"+key, type=Path, required=True)
    a = parser.parse_args()
    print(json.dumps(check_builds(a.parent.resolve(), a.successor.resolve(), a.build_log,
                                  a.parent_types, a.successor_types), indent=2))
