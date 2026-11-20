import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

def run(argv):
    return subprocess.run([os.fsencode(x) for x in argv], capture_output=True)

def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

tool, original = map(Path, sys.argv[1:])
rows = []
with tempfile.TemporaryDirectory() as scratch:
    for mode in ([], ["--force-rpath"]):
        out = Path(scratch) / ("runpath" if not mode else "rpath")
        cmd = run([tool, *mode, "--set-rpath", b"\xff", "--output", out, original])
        assert cmd.returncode == 0, cmd.stderr
        printed = run([tool, "--print-rpath", out])
        guest = run([out])
        assert printed.stdout == b"\xff\n" and printed.returncode == 0 and guest.returncode == 37
        rows.append({"tag": 15 if mode else 29, "output_sha256": digest(out), "printed_hex": printed.stdout.hex(), "guest": guest.returncode})
print(json.dumps({"tool": digest(tool), "original": digest(original), "original_guest": run([original]).returncode, "rows": rows}, indent=2))
