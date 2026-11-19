"""Build the affected research closure in fresh storage on a matching production parent.

Usage: python3 verify.py SDK PROJECT LEAF [LEAF ...]
Add --cases WRITER TRUE APT to exercise the original normal executable afterward.
PROJECT is the lean/ directory of a consistently built production 3b5f6f9.
"""
import argparse
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sdk", type=Path)
parser.add_argument("project", type=Path)
parser.add_argument("leaf", nargs="+")
parser.add_argument("--cases", nargs=3, metavar=("WRITER", "TRUE", "APT"), type=Path)
parser.add_argument("--output", type=Path, help="reserve a new directory for the compiled research closure and manifest")
args = parser.parse_args()
d = Path(__file__).resolve().parent
research = d.parents[3]
insert = d.parents[1]
roots = [d, d.parent, insert / "source-stage", insert / "ordered", insert,
         research / "production-cli-parity" / "output-action",
         research / "dynamic-path-window/insertion/placement/comparison/production-removal"]
project = args.project.resolve()
lean = args.sdk.resolve() / "bin" / "lean"
version = subprocess.check_output([lean, "--version"], text=True).strip()
if "version 4.29.1," not in version:
    raise ValueError(f"unexpected SDK {version}")
imports = re.compile(r"^import\s+([^\s/]+)", re.MULTILINE)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


if args.output:
    args.output = args.output.resolve()
    args.output.mkdir()
with (nullcontext(args.output) if args.output else tempfile.TemporaryDirectory()) as workspace:
    tmp = Path(workspace)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [
        tmp, project / ".lake/build/lib/lean", project / ".lake/packages/Cli/.lake/build/lib/lean"])
    driver = [str(lean), "-j1", "-DwarningAsError=true", "-DmaxHeartbeats=200000"]
    modules = {}

    def build(module):
        if module in modules:
            return
        candidates = [base / f"{module}.lean" for base in roots if (base / f"{module}.lean").is_file()]
        if len(candidates) != 1:
            raise ValueError(f"expected one source for {module}, got {candidates}")
        path = candidates[0]
        original = path.read_text()
        source = original
        if module == "Ordered":
            # The isolated comparison adds Format.putFields. Production instead
            # uses the definitionally identical research abbreviation.
            prefix = "import Patchelf.Elf.ClassPlacement\n"
            assert source.startswith(prefix)
            source = "import OriginalFields\n" + source[len(prefix):]
        deps = imports.findall(source)
        for dep in deps:
            if dep.split(".")[0] not in {"Lean", "Init", "Std", "Patchelf", "Cli"}:
                build(dep)
        selected = tmp / f"{module}.lean"
        selected.write_text(source)
        artifact = tmp / f"{module}.olean"
        subprocess.run([*driver, "-o", artifact.name, selected.name], cwd=tmp, env=env, check=True)
        outputs = {item.name: sha(item) for item in sorted(tmp.glob(module + ".olean*"))}
        modules[module] = dict(source=str(path.relative_to(research)), original=sha(path),
                               compiled_source=sha(selected), artifacts=outputs, imports=deps,
                               physical=len(source.splitlines()), nonblank=sum(bool(line.strip()) for line in source.splitlines()))

    for leaf in args.leaf:
        build(leaf)
    # The audit imports only theorem-bearing modules. Distinct executables own
    # independent declarations named main and must be run individually.
    proof_modules = [m for m in modules if not re.search(r"^def main\b", (tmp/f"{m}.lean").read_text(), re.MULTILINE)]
    audit = ["import Lean", *(f"import {m}" for m in proof_modules),
             "open Lean Elab Command", "run_cmd do", "  let env ← getEnv",
             "  for mod in [" + ",".join("`" + m for m in proof_modules) + "] do",
             '    let some idx := env.getModuleIdx? mod | throwError "missing {mod}"',
             "    let mut count := 0", "    for (decl, _) in env.constants.toList do",
             "      if env.getModuleIdxFor? decl == some idx then",
             "        let axioms ← collectAxioms decl",
             "        unless axioms.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do",
             '          throwError "{decl} uses {axioms}"', "        count := count + 1",
             '    unless count > 0 do throwError "empty {mod}"', '    logInfo m!"{mod} {count}"']
    (tmp/"AuditTyped.lean").write_text("\n".join(audit)+"\n")
    subprocess.run([*driver, "AuditTyped.lean"], cwd=tmp, env=env, check=True)
    if args.cases:
        build("ObservePayload")
        subprocess.run(["python3", "cases.py", lean, *(p.resolve() for p in args.cases)], cwd=d, env=env, check=True)
    record = json.dumps(dict(sdk=version, leaves=args.leaf, modules=modules), indent=2)
    if args.output:
        (tmp/"research-closure.json").write_text(record+"\n")
    print(record)
