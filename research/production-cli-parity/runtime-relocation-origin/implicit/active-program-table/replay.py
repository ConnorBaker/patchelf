"""Measure all four controls against an ordinary command and explicit guest loader."""
import argparse
import hashlib
import json
import resource
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser()
for arg in ["cli", "guest", "sysroot", "sources", "work"]:
    parser.add_argument("--" + arg, type=Path, required=True)
args = parser.parse_args()
args.work.mkdir()
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
run = lambda *xs: subprocess.run(xs, cwd=args.work, capture_output=True, timeout=20)
digest = lambda data: hashlib.sha256(data).hexdigest()
result = {}
for name in ["real-live", "nominal-live", "both", "neither"]:
    source = args.sources / name
    changed = args.sources / (name + "-intervene")
    original = source.read_bytes()
    dest = args.work / name
    dest.write_bytes(b"sentinel")
    edit = run(args.cli, "--set-rpath", "yy/bbb", "--output", dest, source)
    assert source.read_bytes() == original
    assert edit.returncode and dest.read_bytes() == b"sentinel"
    native = [run(args.guest, "-L", args.sysroot, f).returncode for f in (source, changed)]
    result[name] = dict(source=digest(original), intervention=digest(changed.read_bytes()),
                        guest=native, command=edit.returncode, error=edit.stderr.decode().strip())
print(json.dumps(dict(editor=digest(args.cli.read_bytes()), cases=result), indent=2))
