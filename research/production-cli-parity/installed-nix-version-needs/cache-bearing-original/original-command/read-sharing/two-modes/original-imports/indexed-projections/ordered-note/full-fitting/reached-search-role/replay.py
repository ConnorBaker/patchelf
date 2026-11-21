"""Requires the pinned Lean SDK on PATH and absolute joined imports in LEAN_PATH."""
from hashlib import sha256
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
env = os.environ.copy()
imports = [Path(p).resolve() for p in env["LEAN_PATH"].split(os.pathsep)]
for line in (here / "inputs.sha256").read_text().splitlines():
    digest, name = line.split()
    file = next(root / name for root in imports if (root / name).is_file())
    assert sha256(file.read_bytes()).hexdigest() == digest, file
with tempfile.TemporaryDirectory() as work:
    env["LEAN_PATH"] = os.pathsep.join([work, *map(str, imports)])
    for mod in ["ReachedJudge", "JudgeCases"]:
        shutil.copy(here / (mod + ".lean"), work)
        subprocess.run(["lean", "-DwarningAsError=true", "-o", mod + ".olean", mod + ".lean"], cwd=work, env=env, check=True)
    subprocess.run(["leanchecker", "ReachedJudge"], cwd=work, env=env, check=True)
    out = subprocess.check_output(["lean", "--run", "JudgeCases.lean"], cwd=work, env=env)
    assert out == (here / "cases.log").read_bytes()
