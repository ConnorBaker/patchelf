"""Check the failing ordinary command's elected original ranges and destination contents."""

from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

w, sdk = map(Path, sys.argv[1:])
source = w / "first/61-cli-program-roles/source"
dest = w / "61-destination"
original = source.read_bytes()
dest.write_bytes(b"already here")
destTime = dest.stat().st_mtime_ns
env = dict(os.environ, LEAN_PATH=str(w / "lib"))
result = subprocess.run(
    [w / "vm-case", "--set-rpath", "/x", "--output", dest, source],
    env=env,
    capture_output=True,
    text=True,
)
assert (
    result.returncode == 1
    and result.stderr == "patchelf: initial LOAD tail overlaps an owned output\n"
)
assert (
    source.read_bytes() == original
    and dest.read_bytes() == b"already here"
    and dest.stat().st_mtime_ns == destTime
)
report = {
    "source": hashlib.sha256(original).hexdigest(),
    "args": ["--set-rpath", "/x", "--output", "destination", "source"],
    "status": 1,
    "error": result.stderr.strip(),
    "unchangedSource": True,
    "untouchedDestination": True,
}
prior = w / "61-selected"
subprocess.run(
    [w / "prior-native", "--set-rpath", "/x", "--output", prior, source], check=True
)
report["selectedOutput"] = hashlib.sha256(prior.read_bytes()).hexdigest()
report["selectedProposal"] = subprocess.check_output(
    [sdk / "lean", "--run", w / "Refusal.lean", source, prior], env=env, text=True
).splitlines()
(w / "boundary.json").write_text(json.dumps(report, indent=2))
