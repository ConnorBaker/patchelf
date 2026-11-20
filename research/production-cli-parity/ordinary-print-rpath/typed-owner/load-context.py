"""Open the same AArch64 bytes through the kernel, the explicit loader, and dlopen."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser()
for key in ("loader", "cases", "providers", "out"):
    p.add_argument("--" + key, type=lambda s: Path(s).resolve(), required=True)
a = p.parse_args()
out = {}
for image in sorted(a.cases.iterdir()):
    if image.suffix or not image.is_file() or not image.name.startswith("rows-opposite"):
        continue
    data = image.read_bytes()
    row = {"sha256": hashlib.sha256(data).hexdigest()}
    for k, cmd in {"exec": [image, "--version"], "explicit": [a.loader, image, "--version"],
                   "dlopen": ["python3", "-c", "import ctypes,sys; ctypes.CDLL(sys.argv[1])", image]}.items():
        r = subprocess.run(cmd, cwd=a.providers, capture_output=True,
                           env={"PATH": os.defpath, "LC_ALL": "C"}, timeout=15)
        row[k] = {"status": r.returncode, "stdout": r.stdout.decode(errors="replace").strip(),
                  "stderr": r.stderr.decode(errors="replace").replace(str(image), image.name).strip()}
    assert image.read_bytes() == data
    out[image.name] = row
a.out.write_text(json.dumps(out, indent=2) + "\n")
