"""Run the Lean package interpretation on independent file and directory readings."""
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile

import metadata
import native

HERE = Path(__file__).resolve().parent
SDK = Path(os.environ.get("LEAN_SDK_BIN", Path.home() / ".cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin"))
MODEL = HERE.parent / "PackageBinding.lean"
CONTROLS = HERE / "controls.lean.inc"
ELECTION = native.REPO / "research/dynamic-path-window/insertion/placement/comparison/runtime-newtext/primary/sources/FiniteNeed.lean"
READER = HERE / "ElfInput.lean"
RELEASE = "4533b4dbccd45caad9a0160486193bf38e8fc1ff"
BATTERIES = "4af7237d146261353907b06a01b6f3fc06cfa067"
q = json.dumps


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def n(s):
    return q(s) + ".toUTF8"


def package(row):
    imp = "⟨" + ",".join(n(row[k]) for k in ("owner", "symbol", "version")) + ",false⟩"
    strong = lean_list("(" + n(owner) + "," + n(ver) + ")" for owner, ver in row["strong"])
    path = "⟨" + lean_list(map(n, row["runpath"])) + "," + str(row["inherit_rpath"]).lower() + "⟩"
    return ("{ path := " + path + ", imports := [" + imp + "], needed := "
            + lean_list(map(n, row["needed_order"])) + ", strong := " + strong + " }")


def facts(objects):
    versions, definitions = [], []
    for obj, row in objects.items():
        versions.extend("(" + q(obj) + "," + n(ver) + ")" for ver in row["versions"])
        definitions.extend("((" + ",".join((q(obj), n(sym), n(ver))) + ")," + str(offset) + ")"
                           for sym, ver, offset in row["definitions"])
    names = list(objects)
    aliases = lean_list("(" + str(i) + ",[" + n(objects[name]["soname"]) + "])" for i, name in enumerate(names))
    return ["def roles : List String := " + lean_list(map(q, names)),
            "def aliases : List (Nat × List ByteArray) := " + aliases,
            "def versions : List (String × ByteArray) := " + lean_list(versions),
            "def symbols : List ((String × ByteArray × ByteArray) × Nat) := " + lean_list(definitions)]


WORLD = """
def world (files : List ((ByteArray × ByteArray) × Nat)) (loaded : List (ElfDenotation.FiniteNeed.Resident ByteArray))
    (globals : List String) : World String Nat where
  before := []
  after := []
  openAt d k := files.lookup (d,k)
  resident := loaded
  sonames k := (aliases.lookup k).getD []
  object k := roles[k]?.getD "unregistered"
  advertises o v := versions.contains (o,v)
  definition o i := symbols.lookup (o,i.symbol,i.version)
  scope loaded := globals ++ loaded.map Prod.snd

def showCase (w : World String Nat) (p : Package) : String :=
  match interpret w p with
    | .ok [b] => s!"success {b.named} {b.defining} {b.value}"
    | .ok _ => "unexpected bindings"
    | .error .missingDependency => "object"
    | .error .missingVersion => "version"
    | .error .missingSymbol => "symbol"
    | .error .ownerMismatch => "owner"
"""


def script(clients, objects, cases, paths):
    lines = ["import ElfInput", "open PackageBinding"] + facts(objects) + [WORLD, CONTROLS.read_text()]
    for role, c in clients.items():
        lines.append("def pkg_" + role + " : Package := " + package(c))
    lines += ['#guard rename "libold.so".toUTF8 "libanswer.so".toUTF8 pkg_original == pkg_edited',
              '#guard setRunpath ["$ORIGIN/lib".toUTF8] (rename "libold.so".toUTF8 "libanswer.so".toUTF8 pkg_original) == pkg_composed',
              'def main : IO Unit := do']
    for role, c in clients.items():
        lines.append("  let bytes_" + role + " ← IO.FS.readBinFile " + q(str(paths[role])))
        lines.append("  let byName_" + role + " ← IO.ofExcept (PackageBinding.ElfInput.read bytes_" + role +
                     " [" + n(c["symbol"]) + "])")
        lines.append("  let read_" + role + " ← IO.ofExcept (PackageBinding.ElfInput.readSlots bytes_" + role +
                     " [" + str(clients["original"]["slot"]) + "])")
        lines.append("  unless read_" + role + " == byName_" + role + ' do throw (IO.userError "slot and name disagree")')
        lines.append("  unless read_" + role + " == pkg_" + role + ' do throw (IO.userError "ELF readers disagree")')
    lines += ['  unless rename "libold.so".toUTF8 "libanswer.so".toUTF8 read_original == read_edited do throw (IO.userError "rename")',
              '  unless setRunpath ["$ORIGIN/lib".toUTF8] (rename "libold.so".toUTF8 "libanswer.so".toUTF8 read_original) == read_composed do throw (IO.userError "path")']
    names = list(objects)
    for case in cases:
        opens = lean_list("((" + n(d) + "," + n(k) + ")," + str(names.index(o)) + ")" for d, k, o in case["files"])
        resident = (lean_list(["⟨" + str(names.index(case["resident"])) + ",[" + n(objects[case["resident"]]["soname"]) + "]⟩"])
                    if case["resident"] else "[]")
        scope = lean_list(map(q, case["global"]))
        lines += ["  IO.println (showCase (world " + opens + " " + resident + " " + scope + ") read_" + case["client"] + ")"]
    return "\n".join(lines) + "\n"


def compile_reader(w, research_revision=None):
    """Return a clean Lean environment and the hashes of the recompiled reader closure."""
    env = {"PATH": str(SDK) + ":" + os.defpath, "LEAN_PATH": str(w), "LC_ALL": "C"}
    compiled = {}
    def build(name, data):
        file = Path(*name.split(".")).with_suffix(".lean")
        for dep in re.findall(rb"^(?:(?:public|private|meta) )*import ((?:Editor|Batteries)\.[\w.]+)$", data, re.M):
            module = dep.decode()
            if module in compiled:
                continue
            sub = module.replace(".", "/") + ".lean"
            if module.startswith("Editor."):
                repo, source = native.REPO, RELEASE + ":editor/" + sub
            else:
                repo, source = native.REPO / "editor/proofs/.lake/packages/batteries", BATTERIES + ":" + sub
            build(module, subprocess.check_output(["git", "-C", repo, "show", source]))
        (w / file).parent.mkdir(parents=True, exist_ok=True)
        (w / file).write_bytes(data)
        options = [] if name.startswith(("Editor.", "Batteries.")) else ["-DwarningAsError=true"]
        subprocess.run(["lean", *options, "-o", file.with_suffix(".olean"), file], cwd=w, env=env,
                       check=True, stdout=sys.stderr)
        compiled[name] = hashlib.sha256(data).hexdigest()
    for src in (ELECTION, MODEL, READER):
        data = (subprocess.check_output(["git", "-C", native.REPO, "show", f"{research_revision}:{src.relative_to(native.REPO)}"])
                if research_revision else src.read_bytes())
        build(src.stem, data)
    return env, compiled


def run(w, editor):
    inputs = (MODEL, ELECTION, READER, CONTROLS, HERE / "native.py", HERE / "metadata.py", Path(__file__), native.GENERATOR)
    inputs_before = {p.name: native.sha(p) for p in inputs}
    files = native.prepare(w, editor)
    cases = native.CASES
    clients = {role: metadata.client(files[role]) for role in sorted({case[1] for case in cases})}
    objfiles = {k: v for k, v in files.items() if k not in clients}
    assert len({(p.stat().st_dev, p.stat().st_ino) for p in objfiles.values()}) == len(objfiles)
    objects = {k: metadata.provider(v) for k, v in objfiles.items()}
    contexts = [{"case": label, "client": sub, "resident": prior, "global": [prior] if mode in ("GLOBAL", "PRELOAD") else [],
                 "files": metadata.available(files[sub], clients[sub], objfiles, w)} for label, sub, prior, mode, *_ in cases]
    lean_src = script(clients, objects, contexts, {k: files[k].relative_to(w) for k in clients})
    (w / "Case.lean").write_text(lean_src)
    env, compiled = compile_reader(w)
    interpreted = subprocess.run(["lean", "-DwarningAsError=true", "--run", "Case.lean"], cwd=w, env=env, text=True, stdout=subprocess.PIPE)
    if interpreted.returncode:
        raise RuntimeError(interpreted.stdout)
    got = interpreted.stdout.splitlines()
    subprocess.run(["leanchecker", "--fresh", "PackageBinding"], check=True, cwd=w, env=env, stdout=sys.stderr)
    # Native consequences are collected after model execution, independently of the table readers.
    observed = native.run_cases(w, files)
    for context, prediction in zip(contexts, got, strict=True):
        actual = observed[context["case"]]
        result = [actual["phase"]]
        if actual["phase"] == "success":
            result.extend([actual["obligation"], actual["binding"], str(actual["offset"])])
        assert prediction.split() == result, (context, prediction, actual)
        context.update(prediction=prediction, traced_version_owner=actual["obligation"], call=actual["call"], retained=actual.get("retained"))
    assert inputs_before == {p.name: native.sha(p) for p in inputs}, "inputs changed during replay"
    return {"compiled_sources": compiled, "editor_revision": RELEASE, "batteries_revision": BATTERIES,
            "editor": native.sha(editor), "sdk": subprocess.check_output([SDK / "lean", "--version"], text=True).strip(),
            "platform": os.uname().machine, "libc": os.confstr("CS_GNU_LIBC_VERSION"),
            "sources": inputs_before,
            "file_sha256": {k: native.sha(p) for k, p in files.items()}, "clients": clients, "providers": objects,
            "elaborated_client_sha256": hashlib.sha256(lean_src.encode()).hexdigest(), "cases": contexts}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="elf-package-meaning-") as tmp:
        print(json.dumps(run(Path(tmp), Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else native.EDITOR), indent=2))
