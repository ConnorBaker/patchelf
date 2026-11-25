"""Build the isolated shared-reader candidate, compare the primitive meanings and native package outcomes."""
from io import BytesIO
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
PRODUCT = "4533b4dbccd45caad9a0160486193bf38e8fc1ff"
RESEARCH = "76d18805b64c0173202e9f56f6fdea4c35773939"
SUITE = Path("research/denotation/package-binding")
NEED = "research/dynamic-path-window/insertion/placement/comparison/runtime-newtext/primary/sources/FiniteNeed.lean"
GENERATOR = "research/compact-editor/shared-path-inventory/ordered-resident/packages.py"


def output(*args, cwd=REPO):
    return subprocess.check_output(args, cwd=cwd)


def archive(w, rev, *paths):
    with tarfile.open(fileobj=BytesIO(output("git", "archive", rev, *paths))) as files:
        files.extractall(w, filter="data")


def laws(old):
    def section(start, end):
        return old[old.index(start):old.index(end)]
    return ("import Editor.DynamicRead\nopen Editor Header\nnamespace Before\nprivate abbrev E := Except String\n" +
            section("private def require", "open Header (Area Entry)").replace("private def", "def") +
            section("abbrev WordRow", "abbrev namedScope") +
            section("private def mapped", "/-- A declared file origin").replace("private def", "def") +
            "end Before\n" + (HERE / "laws.lean.inc").read_text())


def counts(receipt, src, modules):
    owned = {}
    for module, digest in receipt["compiled_sources"].items():
        if module.startswith("Batteries."):
            continue
        f = src / (module.replace(".", "/") + ".lean") if module.startswith("Editor.") else modules[module]
        data = f.read_bytes()
        assert hashlib.sha256(data).hexdigest() == digest, module
        owned[module] = len(data.splitlines())
    return owned


def audit(w, env):
    # Private proof imports still point to their original exported names.
    proofs = w / "editor/proofs"
    editor = w / "editor"
    batteries = REPO / "editor/proofs/.lake/packages/batteries"
    assert output("git", "rev-parse", "HEAD", cwd=batteries).decode().strip() == "4af7237d146261353907b06a01b6f3fc06cfa067"
    subprocess.run(["lake", "build", "+Editor.TerminalRow", "+Editor.SearchPath.FirstProvider"],
                   cwd=editor, env=env, check=True)
    env = dict(env, LEAN_PATH=os.pathsep.join(map(str, (proofs, editor / ".lake/build/lib/lean",
                                                        batteries / ".lake/build/lib/lean"))))
    done = set()

    def compile_deps(text):
        for name in re.findall(r"^import (\w+)$", text, re.M):
            src = proofs / (name + ".lean")
            if not src.is_file() or name in done:
                continue
            compile_deps(src.read_text())
            subprocess.run(["lean", "-DmaxHeartbeats=200000", "-DwarningAsError=true", "-o",
                            name + ".olean", src.name], cwd=proofs, env=env, check=True)
            done.add(name)

    source = (proofs / "Audit.lean").read_text()
    compile_deps(source)
    result = subprocess.run(["lean", "Audit.lean"], cwd=proofs, env=env, stdout=subprocess.PIPE, text=True)
    changed = "dd023dc7369c7292875519126d2d28b82f884abb0114fa4b26678dfdda284cd1"
    assert result.returncode == 1 and ("registered types changed: " + changed) in result.stdout
    (proofs / "DumpTypes.lean").write_text(source[:source.index("  let digest")] +
                                          '  IO.FS.writeFile "after.types" types\n')
    subprocess.run(["lean", "DumpTypes.lean"], cwd=proofs, env=env, check=True)
    types = (proofs / "after.types").read_bytes()
    alias = b"`_private.Editor.DynamicRead"
    sections = re.split(rb"^(\S+): Lean\.", types, flags=re.M)
    changed_roots = [n.decode() for n,t in zip(sections[1::2], sections[2::2], strict=True) if alias in t]
    assert changed_roots == ["Editor.Dynamic.neededLines_source"] and types.count(alias) == 2
    assert hashlib.sha256(types.replace(alias, b"`_private.Editor.Dynamic")).hexdigest() == \
        "9822491d44a21b3960eec22e3b8c0a711a79afd454642c2d221b966d5b5b3aaf"
    print("The frozen type audit rejected two private alias origins in one of 37 registered types.")


def run(w):
    archive(w, PRODUCT, "editor")
    archive(w, RESEARCH, SUITE, "research/denotation/PackageBinding.lean", NEED, GENERATOR)
    sys.path.insert(0, str(w / SUITE))
    import compare
    baseline = json.loads((w / SUITE / "agreement.json").read_text())
    modules = {p.stem: p for p in (compare.READER, compare.MODEL, compare.ELECTION)}
    before = counts(baseline, w / "editor", modules)
    dyn = w / "editor/Editor/Dynamic.lean"
    (w / "Laws.lean").write_text(laws(dyn.read_text()))
    old_lines = len(dyn.read_bytes().splitlines())
    subprocess.run(["git", "apply", HERE / "candidate.patch"], check=True, cwd=w)
    new_lines = sum(len((w / ("editor/Editor/" + file + ".lean")).read_bytes().splitlines())
                    for file in ("Dynamic", "DynamicRead"))
    assert new_lines - old_lines == 14
    # The ordinary source tree read by the existing harness lives only in this temporary Git object store.
    subprocess.run(["git", "init", "-q"], cwd=w, check=True)
    subprocess.run(["git", "add", "editor/Editor"], cwd=w, check=True)
    compare.RELEASE = output("git", "write-tree", cwd=w).decode().strip()
    env = dict(os.environ, PATH=str(compare.SDK) + ":" + os.defpath)
    subprocess.run(["lake", "build", "patchelf", "+Editor.DynamicPrefixProof"], cwd=w / "editor", env=env, check=True)
    env["LEAN_PATH"] = str(w / "editor/.lake/build/lib/lean")
    subprocess.run(["lean", "-DwarningAsError=true", "-o", "Laws.olean", "Laws.lean"], cwd=w, env=env, check=True)
    if "--audit" in sys.argv:
        audit(w, env)
    cases = w / "cases"
    cases.mkdir()
    result = compare.run(cases, w / "editor/.lake/build/bin/patchelf")
    after = counts(result, w / "editor", modules)
    assert (sum(before.values()), sum(after.values())) == (3551, 1512)
    assert len(result["cases"]) == 11 and result["cases"] == baseline["cases"]
    assert result["file_sha256"] == baseline["file_sha256"]
    print(json.dumps({"before": before, "after": after, "ordinary_delta": new_lines - old_lines,
                      "native": result["editor"], "equal_package_files": len(result["file_sha256"]),
                      "equal_cases": len(result["cases"])}, indent=2))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-split-reader-") as temp:
        run(Path(temp))
