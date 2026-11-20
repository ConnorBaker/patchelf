"""Check the actual imported geometry proof on a combined, independently built production."""
import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import subprocess


@cache
def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_git(repo, revision, name):
    return subprocess.check_output(["git", "-C", repo, "show", f"{revision}:lean/{name}"])


def check(condition, message):
    if not condition:
        raise ValueError(message)


def main(args):
    source, previous = args.joint.resolve(), args.standalone.resolve()
    jointpin = subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip()
    previouspin = "6a5791cc3765ce97744e6c51b8b48e3513097758"
    check(jointpin == args.source, "joint revision")
    counts = {}
    allnames = set()
    for module in ("Patchelf.Elf.GrowEOF", "Patchelf.Elf.Encoder"):
        original, fresh = [json.loads((root/".lake/build/ir"/Path(*module.split("."))).with_suffix(".setup.json").read_text())
                           for root in (previous, source)]
        old, new = original["importArts"], fresh["importArts"]
        check(set(old) == set(new), "changed transitive import set")
        allnames.update([module, *new])
        count = 0
        for name, values in new.items():
            for v in values:
                actual = Path(v)
                local = source/".lake/build/lib/lean"/Path(*name.split(".")[:-1])/actual.name
                check(actual == local and digest(actual) == digest(local), f"foreign binding {module}/{name}")
                count += 1
        counts[module] = {"recordedImportFacets": count, "transitiveProjectImports": len(new)}
    shas = {}
    for n in sorted(allnames):
        rel = "/".join(n.split("."))+".lean"
        a = read_git(source, jointpin, rel)
        b = read_git(source, previouspin, rel)
        check(a == b == (source/rel).read_bytes() == (previous/rel).read_bytes(), f"changed source {n}")
        shas[n] = hashlib.sha256(a).hexdigest()
    old, new = [json.loads(path.read_text()) for path in (args.previous_types, args.current_types)]
    index = lambda rows: {r["name"]: r for r in rows}
    a, b = index(old), index(new)
    check(a.keys() == b.keys(), "changed declarations")
    for name, r in a.items():
        s = b[name]
        check(all(r[k] == s[k] for k in ("levels","type","value","kind","private")), name)
        check(set(s["axioms"]) <= {"propext","Classical.choice","Quot.sound"}, name)
    return {"standalone": previouspin, "combined": jointpin, "geometrySourceClosure": shas,
            "compiledInputBindings": counts, "identicalOwnedTypes": len(a),
            "identicalPublicDefinitionBodies": sum(not r["private"] and r["kind"] == "definition" for r in a.values()),
            "stockExecutableSha256": digest(source/".lake/build/bin/patchelf")}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for n in ("joint", "standalone", "previous-types", "current-types"):
        p.add_argument("--"+n, type=Path, required=True)
    p.add_argument("--source", required=True)
    print(json.dumps(main(p.parse_args()), indent=2))
