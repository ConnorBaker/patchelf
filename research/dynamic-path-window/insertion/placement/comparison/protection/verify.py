"""Recompile and audit the protection comparisons and replay the fixture controls."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def verify(lake, mathlib, bundle, build, out):
    here = Path(__file__).resolve().parent
    manifest = json.loads((bundle / "manifest.json").read_text())
    inputs = json.loads((here / "controls.json").read_text())
    mods = """RoundedCoverage ProtectedPlacement PrefixProtected SourceProtection PlacementProtection
              RelroSelection EmittedProtection PresealOwner ProtectionReadback PrefixSlackCsimp
              InspectProtection PresealProbe ActualBench""".split()
    env = dict(os.environ, LEAN_PATH=f"{out}:{build / 'olean'}")

    def lean(*args):
        result = subprocess.run([lake, "env", "lean", "-DmaxHeartbeats=200000", *args],
                                cwd=mathlib, env=env, capture_output=True, text=True)
        if result.returncode or "warning:" in result.stdout + result.stderr:
            raise RuntimeError(result.stdout + result.stderr)
        return result.stdout

    def check_input(path, digest):
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, path

    counts = {}
    for name in mods:
        path = here / f"{name}.lean"
        if name == "RoundedCoverage":
            path = here.parent / "library-semantics" / path.name
        shutil.copyfile(path, out / path.name)
        lean("-R", out, "-o", out / f"{name}.olean", out / path.name)
        audit = out / "Audit.lean"
        audit.write_text(f"""import Lean
import {name}
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `{name} | throwError "missing module"
  for (decl, _) in env.constants.toList do
    if env.getModuleIdxFor? decl == some i then
      logInfo m!"OWNED {{decl}}"
      elabCommand (← `(#print axioms $(mkIdent decl)))
""")
        log = lean(audit)
        axioms = {a.strip() for group in re.findall(r"depends on axioms: \[([^\]]*)\]", log)
                  for a in group.split(",")}
        assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, (name, axioms)
        counts[name] = log.count("OWNED ")
        assert counts[name] > 0
    project = set(manifest["modules"]) - set(manifest["main_modules"])
    libraries = project | set(mods[:-3])
    for cli in [None, *mods[-3:]]:
        joint = out / "Joint.lean"
        joint.write_text("".join(f"import {n}\n" for n in sorted(libraries | ({cli} if cli else set()))))
        lean(joint)
    fixtures = [bundle / c["fixture"] for c in inputs["cases"]]
    for f, c in zip(fixtures, inputs["cases"], strict=True):
        check_input(f, c["sha256"])
    output = lean("--run", out / "InspectProtection.lean", inputs["text"], *fixtures)
    assert output.splitlines() == [c["fixture"] + ": " + c["result"] for c in inputs["cases"]]
    negative = out / "nonwritable.elf"
    data = bytearray(fixtures[0].read_bytes())
    change = inputs["flag_mutation"]
    assert data[change["flag_offset"]] == change["old_flags"]
    data[change["flag_offset"]] = change["new_flags"]
    negative.write_bytes(data)
    for f, case in zip([fixtures[0], negative], inputs["flag_cases"], strict=True):
        check_input(f, case["source_sha256"])
        assert lean("--run", out / "PresealProbe.lean", f, case["request"]) == case["stdout"]
    print(json.dumps({"module_owned_declarations": counts, "joint_imports": 4,
                      "source_controls": len(fixtures), "flag_controls": 2}, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["lake", "mathlib", "bundle", "build"]:
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as out:
        verify(args.lake.resolve(), args.mathlib.resolve(), args.bundle.resolve(),
               args.build.resolve(), Path(out))
