"""Run the Lean package interpretation on independent file and directory readings."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import metadata
import native

HERE = Path(__file__).resolve().parent
SDK = Path(os.environ.get("LEAN_SDK_BIN", Path.home() / ".cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin"))
MODEL = HERE.parent / "PackageBinding.lean"
q = json.dumps


def lean_list(items):
    return "[" + ", ".join(items) + "]"


def n(s):
    return q(s) + ".toUTF8"


def package(row):
    imp = "⟨" + ",".join(n(row[k]) for k in ("owner", "symbol", "version")) + "⟩"
    strong = lean_list("(" + n(owner) + "," + n(ver) + ")" for owner, ver in row["strong"])
    return ("{ runpath := " + lean_list(map(n, row["runpath"])) + ", imports := [" + imp + "], needed := "
            + lean_list(map(n, row["needed_order"])) + ", strong := " + strong + " }")


def facts(objects):
    versions, definitions = [], []
    for obj, row in objects.items():
        versions.extend("(" + q(obj) + "," + n(ver) + ")" for ver in row["versions"])
        definitions.extend("((" + ",".join((q(obj), n(sym), n(ver))) + ")," + str(offset) + ")"
                           for sym, ver, offset in row["definitions"])
    return ["def versions : List (String × ByteArray) := " + lean_list(versions),
            "def symbols : List ((String × ByteArray × ByteArray) × Nat) := " + lean_list(definitions)]


WORLD = """
def world (files : List ((ByteArray × ByteArray) × String)) (loaded : List (ByteArray × String))
    (globals : List String) : World String Nat where
  before := []
  after := []
  openAt d k := files.lookup (d,k)
  resident k := loaded.lookup k
  advertises o v := versions.contains (o,v)
  definition o s v := symbols.lookup (o,s,v)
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


def script(clients, objects, cases):
    lines = ["import PackageBinding", "open PackageBinding"] + facts(objects) + [WORLD]
    for role, c in clients.items():
        lines.append("def pkg_" + role + " : Package := " + package(c))
    lines += ['#guard rename "libold.so".toUTF8 "libanswer.so".toUTF8 pkg_original == pkg_edited',
              '#guard setRunpath ["$ORIGIN/lib".toUTF8] (rename "libold.so".toUTF8 "libanswer.so".toUTF8 pkg_original) == pkg_composed',
              'def main : IO Unit := do']
    for case in cases:
        opens = lean_list("((" + n(d) + "," + n(k) + ")," + q(o) + ")" for d, k, o in case["files"])
        resident = (lean_list(["(" + n(objects[case["resident"]]["soname"]) + "," + q(case["resident"]) + ")"])
                    if case["resident"] else "[]")
        scope = lean_list(map(q, case["global"]))
        lines += ["  IO.println (showCase (world " + opens + " " + resident + " " + scope + ") pkg_" + case["client"] + ")"]
    return "\n".join(lines) + "\n"


def run(w, editor):
    inputs = (MODEL, HERE / "native.py", HERE / "metadata.py", Path(__file__), native.GENERATOR)
    inputs_before = {p.name: native.sha(p) for p in inputs}
    files = native.prepare(w, editor)
    cases = native.CASES
    clients = {role: metadata.client(files[role]) for role in sorted({case[1] for case in cases})}
    objfiles = {k: v for k, v in files.items() if k not in clients}
    objects = {k: metadata.provider(v) for k, v in objfiles.items()}
    contexts = [{"case": label, "client": sub, "resident": prior, "global": [prior] if mode in ("GLOBAL", "PRELOAD") else [],
                 "files": metadata.available(files[sub], clients[sub], objfiles, w)} for label, sub, prior, mode, *_ in cases]
    lean_src = script(clients, objects, contexts)
    shutil.copyfile(MODEL, w / "PackageBinding.lean")
    (w / "Case.lean").write_text(lean_src)
    env = {"PATH": str(SDK) + ":" + os.defpath, "LEAN_PATH": str(w), "LC_ALL": "C"}
    subprocess.run(["lean", "-DwarningAsError=true", "-o", "PackageBinding.olean", "PackageBinding.lean"],
                   check=True, cwd=w, env=env, stdout=sys.stderr)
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
    return {"editor": native.sha(editor), "sdk": subprocess.check_output([SDK / "lean", "--version"], text=True).strip(),
            "platform": os.uname().machine, "libc": os.confstr("CS_GNU_LIBC_VERSION"),
            "sources": inputs_before,
            "file_sha256": {k: native.sha(p) for k, p in files.items()}, "clients": clients, "providers": objects,
            "elaborated_client_sha256": hashlib.sha256(lean_src.encode()).hexdigest(), "cases": contexts}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="elf-package-meaning-") as tmp:
        print(json.dumps(run(Path(tmp), Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else native.EDITOR), indent=2))
