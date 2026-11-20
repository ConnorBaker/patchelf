"""Compile the proofs, audit their declarations and exercise actual original-file referrals."""
import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
for arg in ("lean", "project", "fixtures", "out"):
    p.add_argument("--" + arg, type=Path, required=True)
p.add_argument("--corrected", type=Path, help="Corrected copy from sibling native fixture replay")
a = p.parse_args()
root = Path(__file__).resolve().parent
out = a.out.resolve()
out.mkdir(exist_ok=False, parents=True)
project = a.project.resolve()
env = {**os.environ, "LEAN_PATH": str(out)}
lean = [str(a.lean.resolve()), "-DwarningAsError=true", "-DmaxHeartbeats=200000"]
mods = ["GNUReach", "GNUQualification", "Role", "SysVReach", "VersionQualification",
        "ReachFields", "GNUWitness", "RoleWitness"]

def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def run(args):
    return subprocess.run(lean + list(map(str, args)), cwd=root, env=env, text=True,
                          capture_output=True)

def require_ok(result):
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)

def module_sources(names):
    return {n: sha(root / (n + ".lean")) for n in names}

# Every production ancestor comes from the pinned tree. No project artifact is inherited.
production = {}
prodmods = ["Layout", "Basic", "ClassView", "ClassPages", "PathBytes", "ClassPlacement",
            "ClassCacheNotes", "StoredNeeded", "MappedVersym"]
for name in prodmods:
    relative = Path("Patchelf/Elf") / (name + ".lean")
    src = project / relative
    expected = subprocess.check_output(["git", "-C", str(project), "show",
        "0fc303b8f891d4d84fd3bd1ad39e66c73a63ab70:lean/" + str(relative)])
    if src.read_bytes() != expected:
        raise RuntimeError(f"production source mismatch {relative}")
    target = (out / relative).with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    record = subprocess.run([str(a.lean.resolve()), "-R", str(project), "-o", str(target), str(src)],
        cwd=project, env=env, text=True, capture_output=True)
    require_ok(record)
    production[str(relative)] = {"source": sha(src), "artifacts": {
        f.name: sha(f) for f in sorted(target.parent.glob(name + ".*"))}}
artifacts = {}
for mod in mods:
    target = out / (mod + ".olean")
    result = run(["-R", root, "-o", target, root / (mod + ".lean")])
    require_ok(result)
    artifacts[mod] = sha(target)

audit_template = """
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for mod in [MODULES] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for (n,_) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx then
        logInfo m!"OWNED {mod} {n}"
        elabCommand (← `(#print axioms $(mkIdent n)))
"""
audits = {}
for group in (mods[:7], mods[7:]):
    audit = out / ("Audit" + group[-1] + ".lean")
    audit.write_text("import Lean\n" + "".join("import " + n + "\n" for n in group) +
                     audit_template.replace("MODULES", ",".join("`" + n for n in group)))
    result = run([audit])
    require_ok(result)
    owned = re.findall(r"^OWNED (\w+) ", result.stdout, flags=re.M)
    if set(owned) != set(group):
        raise RuntimeError(result.stdout[:1200])
    for axioms in re.findall(r"depends on axioms:\s*\[([^\]]+)\]", result.stdout):
        if set(re.split(r",\s*", axioms.strip())) - {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError(axioms)
    audits.update({n: owned.count(n) for n in group})

src = a.fixtures.resolve() / "alias2.so"
sysv = a.fixtures.resolve() / "sysv-only.so"
assert sha(src) == "7e50371762f5df661f69559bf1608f2e862bf06563a083ad0ab07e5791eb5426"
cases = [(src,4,2,3,True), (src,4,2,4,True), (src,4,1,1,True), (src,4,1,3,False),
         (src,3,2,3,False), (src,4,0,3,False), (sysv,4,2,3,False)]
if a.corrected:
    cases.append((a.corrected.resolve(),4,2,3,True))
records = []
for file, terminal, head, ordinal, expected in cases:
    digest = sha(file)
    result = run(["--run", root / "GNUWitness.lean", file, terminal, head, ordinal])
    success = result.returncode == 0
    rows = result.stdout.strip().splitlines()
    if success != expected or sha(file) != digest:
        raise RuntimeError(str((file, result.stdout, result.stderr)))
    if success:
        assert rows == [f"origin=52 GNU bound=5 reached={ordinal} names=5 index bytes=10"] * 2
    else:
        assert "source" in result.stderr
    records.append({"file": file.name, "sha256": digest, "args": [terminal,head,ordinal],
                    "exit": result.returncode, "stdout": rows, "stderr": result.stderr.strip()})
for file in (src, sysv):
    result = run(["--run", root / "RoleWitness.lean", file])
    require_ok(result)
    rows = [l.split(" origin=")[-1] for l in result.stdout.splitlines() if l.startswith("file=")]
    assert len(rows) == 2 and all("exportBound=5 symbols=5 names=5" in l for l in rows)
    records.append({"file": file.name, "sha256": sha(file), "role_reads": rows})
report = {"production_commit": "0fc303b8f891d4d84fd3bd1ad39e66c73a63ab70",
          "production_fresh": production, "research_source": module_sources(mods), "artifacts": artifacts, "owned": audits,
          "controls": records}
(out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
