#!/usr/bin/env python3
"""Check both public interpretations, the elected-watch counterexample, and literal source certificates."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def contents(path):
    return json.loads(path.read_text())

def declaration(source, start, end):
    return source[source.index(start):source.index(end, source.index(start))].strip()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["parent-bundle", "bundle", "build", "mathlib", "lake", "input", "output-parent"]:
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    baseline, variant, build = [p.resolve() for p in (args.parent_bundle, args.bundle, args.build)]
    transition = contents(HERE / "transition.json")
    assert sha(baseline / "manifest.json") == transition["parent_manifest_sha256"]
    manifest = contents(variant / "manifest.json")
    result = contents(build / "result.json")
    assert result["status"] == "pass" and set(result["sources"]) == set(manifest["modules"])
    for n, module in manifest["modules"].items():
        proof = result["sources"][n]
        assert proof["source_sha256"] == module["sha256"] == sha(variant / module["file"]), n
        assert proof["artifact_sha256"] == sha(build / "olean" / (n + ".olean")), n
    for n, change in transition["changed_sources"].items():
        assert manifest["modules"][n]["sha256"] == change["sha256"], n
    pins = contents(HERE / "evidence/archived-body-pins.json")
    direct = HERE / "controls/DirectOrdinaryComparison.lean"
    assert sha(direct) == pins["control_sha256"]
    comparisons = [
        ("GapInsertion", "constructWithReuse", "def construct (", "archivedScalar", "def archivedTyped "),
        ("TypedGapInsertion", "scheduleWithReuse", "def constructWithReuse ", "archivedTyped", "def withPlacement "),
    ]
    for module, original, until, renamed, new_until in comparisons:
        old = baseline / "sources" / (module + ".lean")
        assert sha(old) == pins["old_files"][module]
        old_text = declaration(old.read_text(), "def " + original + " ", until)
        archived = declaration(direct.read_text(), "def " + renamed + " ", new_until)
        assert old_text.replace("def " + original + " ", "def " + renamed + " ", 1) == archived
        assert manifest["modules"][module]["sha256"] == pins["actual_in_place_source"][module]

    out = Path(tempfile.mkdtemp(prefix="placement-check-", dir=args.output_parent.resolve()))
    env = {k: os.environ[k] for k in ["HOME", "PATH", "LANG", "LC_ALL", "ELAN_HOME", "TMPDIR"] if k in os.environ}
    env["LEAN_PATH"] = str(build / "olean")
    mathlib, lake = args.mathlib.resolve(), args.lake.resolve()
    assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, env=env, text=True).strip() == manifest["mathlib_commit"]
    version = subprocess.check_output([lake, "env", "lean", "--version"], cwd=mathlib, env=env, text=True)
    assert manifest["lean_commit"] in version
    lean = [lake, "env", "lean", "-DmaxHeartbeats=200000"]
    def run(label, cmd, runtime_env):
        proc = subprocess.run(cmd, cwd=mathlib, env=runtime_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (out / (label + ".log")).write_text(proc.stdout)
        assert proc.returncode == 0 and "warning:" not in proc.stdout, out / (label + ".log")
        return proc.stdout

    run("direct-equations", lean + ["-R", direct.parent, "-o", out / "DirectOrdinaryComparison.olean", direct], env)
    audit = out / "Audit.lean"
    audit.write_text("""import Lean
import DirectOrdinaryComparison
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `DirectOrdinaryComparison | throwError "missing comparison module"
  for (name, _) in env.constants.toList do
    if env.getModuleIdxFor? name == some idx then
      logInfo m!"OWNED {name}"
      elabCommand (← `(#print axioms $(mkIdent name)))
""")
    log = run("audit", lean + [audit], dict(env, LEAN_PATH=str(out) + os.pathsep + env["LEAN_PATH"]))
    axioms = {a.strip() for words in re.findall(r"depends on axioms: \[([^]]*)\]", log) for a in words.split(",")}
    assert axioms <= STANDARD_AXIOMS and log.count("OWNED ") == 38
    source = args.input.resolve()
    expected = "a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635"
    assert sha(source) == expected
    changed = out / "changed-watch.elf"
    image = bytearray(source.read_bytes())
    image[0xff80] ^= 1
    changed.write_bytes(image)
    observed = run("watch", lean + ["--run", HERE / "controls/PlacementChallenge.lean", source, changed], env)
    assert "equal complete placements, unequal elected source reads, both target reads retain their source (64 bytes)" in observed
    source_check = HERE.parent / "useful-public-insertion/replay-useful.py"
    assert sha(source_check) == "1f7d01401da9b19758e7982bc6e85f410031af2471986f04e7c9f12c1f9be5ad"
    run("literal", [sys.executable, source_check, "--bundle", variant, "--build", build,
        "--mathlib", mathlib, "--lake", lake, "--input", source, "--out", out / "literal"], env)
    literal = contents(out / "literal/report.json")
    assert literal["status"] == "pass" and len(literal["cases"]) == 4 and sha(source) == expected
    normal_cases = contents(HERE / "evidence/normal-baseline-cases.json")
    for case in normal_cases:
        src = baseline / case["input"]
        assert sha(src) == case["input_sha256"]
        module = case["module"]
        dst = out / (module + "-" + src.stem + "-" + case["action"] + ".elf")
        cmd = lean + ["--run", variant / manifest["modules"][module]["file"], src, dst, case["action"], case["text"]]
        proc = subprocess.run(cmd, cwd=mathlib, env=env, capture_output=True, text=True)
        assert (proc.returncode, proc.stdout, proc.stderr) == (case["returncode"], "", case["error"]), case
        assert (sha(dst) if dst.exists() else None) == case["output_sha256"] and sha(src) == case["input_sha256"], case
    report = {"status": "pass", "input_sha256": expected, "changed_watch_sha256": sha(changed),
              "axioms": sorted(axioms), "owned_comparison_declarations": 38, "literal_cases": literal["cases"],
              "matched_normal_cli_cases": len(normal_cases)}
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(out / "report.json")

if __name__ == "__main__":
    main()
