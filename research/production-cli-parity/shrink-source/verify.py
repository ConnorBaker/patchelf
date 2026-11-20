"""Check the two proof modules against their corresponding built production sources."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("sdk", type=Path)
parser.add_argument("baseline_lean", type=Path)
parser.add_argument("candidate_lean", type=Path)
args = parser.parse_args()
lean = args.sdk.resolve() / "bin/lean"
sdk = subprocess.check_output([lean, "--version"], text=True).strip()
assert "version 4.29.1" in sdk and "f72c35b3f637c8c6571d353742168ab66cc22c00" in sdk
here = Path(__file__).resolve().parent
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
records = {}
for mod, root in [("Search", args.baseline_lean), ("RawSearch", args.candidate_lean)]:
    root = root.resolve()
    with tempfile.TemporaryDirectory(prefix="patchelf-shrink-proof-") as tmp:
        out = Path(tmp)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [out, root/".lake/build/lib/lean",
                                                                     root/".lake/packages/Cli/.lake/build/lib/lean"]))}
        (out/f"{mod}.lean").write_bytes((here/f"{mod}.lean").read_bytes())
        def compile(*opts):
            result = subprocess.run([lean, "-j1", "-DwarningAsError=true", "-DmaxHeartbeats=200000", *opts],
                                    cwd=out, env=env, text=True, stdout=subprocess.PIPE)
            if result.returncode:
                print(result.stdout, file=sys.stderr)
                result.check_returncode()
            return result.stdout
        compile("-o", f"{mod}.olean", f"{mod}.lean")
        (out/"Audit.lean").write_text(f"""import Lean
import {mod}
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{mod} | throwError "module missing"
  let mut count := 0
  for (name, _) in env.constants.toList do
    if env.getModuleIdxFor? name == some idx then
      let axioms ← collectAxioms name
      unless axioms.all ([`propext,`Classical.choice,`Quot.sound].contains ·) do
        throwError "{{name}} uses {{axioms}}"
      count := count + 1
  unless count > 0 do throwError "empty module"
  logInfo m!"owned {{count}}"
""")
        n = re.search(r"^owned (\d+)$", compile("Audit.lean"), re.MULTILINE)
        assert n is not None
        records[mod] = {"source": digest(out/f"{mod}.lean"), "olean": digest(out/f"{mod}.olean"),
                        "owned_std3": int(n[1]), "CLI_source": digest(root/"Patchelf/CLI.lean"),
                        "CLI_olean": digest(root/".lake/build/lib/lean/Patchelf/CLI.olean")}
print(json.dumps({"sdk":sdk, "research_modules":records},indent=2))
