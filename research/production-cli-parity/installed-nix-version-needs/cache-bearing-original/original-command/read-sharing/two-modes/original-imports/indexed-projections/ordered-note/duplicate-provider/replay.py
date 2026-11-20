"""Run with a pinned source ELF, Lean 4.29.1, and the full-fitting LEAN_PATH."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp:
    scratch = Path(tmp)
    result = subprocess.check_output(
        [sys.executable, here / "generate.py", sys.argv[1], scratch], text=True)
    if json.loads(result) != json.loads((here / "results.json").read_text()):
        raise SystemExit("fixture or native result differs")
    coordinates = (scratch / "args").read_text().split()
    output = subprocess.check_output(
        [os.environ.get("LEAN", "lean"), "-DwarningAsError=true", "--run",
         here / "Probe.lean", scratch, *coordinates], text=True)
    if output != (here / "reader.log").read_text():
        raise SystemExit("reader counts or diagnostics differ")
    print(output, end="")
