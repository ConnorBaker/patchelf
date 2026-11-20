"""Verify the fitting-rights extension on the verified full-fitting parent."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

packet, src, lib, out, sdk = map(Path, sys.argv[1:])
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
names = "WalkNames LoopRights PreparedRights AssignRights ScheduleRights SourceRoleView LinkedNamesHeld RecordExtent PlanLiveRoots FittingLive".split()
out.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, lib])))
records = {}
for name in names:
    source = (src if name == "WalkNames" else packet) / (name + ".lean")
    product = out / (name + ".olean")
    direct = subprocess.check_output([sdk/"bin/lean", "--deps", source], env=env, text=True).splitlines()
    parents = {}
    for item in map(Path, direct):
        for root in (out, lib):
            if item.is_relative_to(root):
                parents[".".join(item.relative_to(root).with_suffix("").parts)] = digest(item)
                break
    subprocess.run([sdk/"bin/lean", "-DwarningAsError=true", "-o", product, source],
                   cwd=source.parent, env=env, check=True)
    records[name] = dict(source=digest(source), olean=digest(product), direct=parents,
                         physical=len(source.read_text().splitlines()))
subprocess.run([sdk/"bin/leanchecker", "FittingLive"], cwd=out, env=env, check=True)
(out / "bindings.json").write_text(json.dumps(records, indent=2, sort_keys=True) + "\n")
expected = json.loads((packet / "bindings.json").read_text())
if records != expected:
    raise SystemExit("Compiler bindings differ from the frozen fitting-rights packet")
