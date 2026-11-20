"""Replay with the pinned product library in LEAN_PATH and SDK on PATH."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
cost = json.loads((here / "cost.json").read_text())
fixture = Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory() as tmp:
    env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
    for name in cost["added"]:
        source = Path(tmp) / (name + ".lean")
        source.write_bytes((here / source.name).read_bytes())
        subprocess.run(["lean", "-DwarningAsError=true", "-o", name + ".olean", source.name],
                       cwd=tmp, env=env, check=True)
        subprocess.run(["leanchecker", name], cwd=tmp, env=env, check=True)
    out = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", here / "Case.lean",
         fixture / "cached-consumer.so", fixture / "ordinary.so", fixture / "forced.so"],
        cwd=tmp, env=env, text=True)
    if out != (here / "cases.log").read_text():
        raise SystemExit("relocation, file size or role count differs")
    print(out, end="")
