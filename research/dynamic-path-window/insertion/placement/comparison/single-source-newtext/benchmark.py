"""Time the actual warmed CLI declarations on the immutable apt fixture."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for flag in ["lake", "mathlib", "old-imports", "imports", "out"]:
    parser.add_argument("--" + flag, required=True, type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
source = here.parent / "runtime-newtext/fixtures/apt.elf"
out = args.out.resolve()
out.mkdir(parents=True)
base = {k: v for k, v in os.environ.items()
        if k in {"PATH", "HOME", "TMPDIR", "LANG", "LC_ALL", "ELAN_HOME"}}
batches = []
for i, old in enumerate([True, False, False, True]):
    module = "CertifiedNewTextMain" if old else "SingleSourceMain"
    measurement = out / f"Timed{i}.lean"
    measurement.write_text(f"import {module}\n" + """
def benchmarkSourceCertificate : IO Unit := do
  let some input ← IO.getEnv "ELF_MEASURE_INPUT" | throw (IO.userError "missing source")
  let some output ← IO.getEnv "ELF_MEASURE_OUT" | throw (IO.userError "missing destination")
  for i in [:9] do
    let start ← IO.monoNanosNow
    main [input,output,"$ORIGIN/lib"]
    let elapsed := (← IO.monoNanosNow) - start
    IO.println s!"MEASURE {i} {elapsed}"
#eval benchmarkSourceCertificate
""")
    output = out / f"{i}.elf"
    env = dict(base, ELF_MEASURE_INPUT=str(source), ELF_MEASURE_OUT=str(output),
               LEAN_PATH=str((args.old_imports if old else args.imports).resolve()))
    proc = subprocess.run([args.lake.resolve(), "env", "lean", "-DwarningAsError=true",
                           "-DmaxHeartbeats=200000", measurement], cwd=args.mathlib.resolve(),
                          env=env, capture_output=True, text=True, check=True)
    digest = hashlib.sha256(output.read_bytes()).hexdigest()
    assert digest == "a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886"
    samples = [int(ns) for ns in re.findall(r"MEASURE \d+ (\d+)", proc.stdout)]
    assert len(samples) == 9
    batches.append(dict(module=module, ns=samples, output_sha256=digest))
(out / "report.json").write_text(json.dumps(batches, indent=2) + "\n")
