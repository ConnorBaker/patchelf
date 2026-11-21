"""Run against the original bound lower modules on Lean 4.29.1, or their identical successors."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
roots = [Path(x).resolve() for x in os.environ["LEAN_PATH"].split(os.pathsep) if x]
record = json.loads(gzip.decompress((here / "baseline/public-bindings.json.gz").read_bytes()))
cases = json.loads((here / "result.json").read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
leaves = cases["baseline"]["leaves"]

for module, row in record["nodes"].items():
    if module not in leaves:
        relative = Path(*module.split(".")).with_suffix(".olean")
        path = next(root / relative for root in roots if (root / relative).is_file())
        assert sha(path) == row["artifact"], module

with tempfile.TemporaryDirectory() as tmp:
    for name, data in cases.items():
        work = Path(tmp) / name
        work.mkdir()
        for module in data["leaves"]:
            shutil.copy2(here / "baseline" / (module + ".lean"), work)
        patches = {"baseline": [], "generic": ["direct"], "wp": ["direct", "wp"], "carry": ["carry"]}
        for patch in patches[name]:
            subprocess.run(["patch", "-s", "-p0", "-i", str(here / (patch + ".patch"))], cwd=work, check=True)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [work, *roots]))}
        for module in ["ModePublishedRoles", "PublicSource", "PublicationSpec", "PublicFile"]:
            if module not in data["leaves"]:
                continue
            source = work / (module + ".lean")
            assert sha(source) == data["leaves"][module]["source"], module
            subprocess.run(["lean", "-DwarningAsError=true", "-R", ".", "-o", module + ".olean", source.name],
                           cwd=work, env=env, check=True)
        subprocess.run(["leanchecker", "PublicFile"], cwd=work, env=env, check=True)
