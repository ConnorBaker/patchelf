"""Rebuild the Lean constructor and test both independently selected ELF views."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
for name in ["sdk", "lib", "fixtures", "work"]:
    parser.add_argument("--" + name, type=Path, required=True)
a = parser.parse_args()
here = Path(__file__).resolve().parent
work = a.work.resolve()
work.mkdir()
env = dict(os.environ, PATH=str(a.sdk.resolve() / "bin") + ":" + os.environ["PATH"],
           LEAN_PATH=f"{work}:{a.lib.resolve()}")

def run(*args, success=True):
    p = subprocess.run(args, capture_output=True, text=True, env=env, cwd=work)
    assert (p.returncode == 0) == success, (args, p.stdout, p.stderr)
    return p.stdout.strip() if success else p.stderr.strip()

modules = ["CallableLookup", "CommonBucket", "BucketWire", "BucketMain"]
for module in modules:
    src = (here.parent if module == "CallableLookup" else here) / (module + ".lean")
    shutil.copy(src, work)
    run("lean", "-DwarningAsError=true", "-o", module + ".olean", src.name)
run("leanchecker", *modules)
report = {}
for style in ["gnu", "both"]:
    def file(suffix):
        return a.fixtures.resolve() / (style + suffix + ".so")
    def check(name, left, right, success=True):
        return run("lean", "--run", "BucketMain.lean", file(""), file("-section"), name,
                   file(left), file(right), success=success)
    result = check("pati", "-one-bucket", "-one-bucket-section")
    assert result == "2090608115 32 bytes; both elected tables and all queries agree"
    assert check("changed", "-never-read", "-never-read") == "incompatible"
    wrong_wire = check("pati", "-common", "-common-section", success=False)
    wrong_role = check("pati", "-one-bucket", "-one-bucket", success=False)
    assert "disagree" in wrong_wire and "disagree" in wrong_role
    rows = []
    for suffix, expected in [("-one-bucket", "path"), ("-one-bucket-section", "pati")]:
        f = file(suffix)
        hits = json.loads(run(sys.executable, here.parent / "replay.py", "native", f, "path", "pati"))
        assert hits[expected] is not None and sum(v is not None for v in hits.values()) == 1
        rows.append(dict(sha256=hashlib.sha256(f.read_bytes()).hexdigest(), hits=hits))
    report[style] = dict(result=result, native=rows, incompatible="changed",
                         rejects=["two buckets with equal lookup", "same table with wrong symbol role"])
print(json.dumps(report, indent=2))
