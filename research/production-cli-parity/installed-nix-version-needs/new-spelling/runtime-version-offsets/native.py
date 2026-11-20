"""Run both ordinary flag requests and the two original versioned calls."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

source_dir, editor, output_dir = (Path(arg).resolve() for arg in sys.argv[1:])
output_dir.mkdir()
for provider in ("old", "new", "providers"):
    (output_dir / provider).symlink_to(source_dir / provider)
results = {}
for name in json.loads((source_dir / "sources.json").read_bytes()):
    for mode, flags in (("normal", []), ("force", ["--force-rpath"])):
        result = output_dir / f"{name}-{mode}.so"
        result.write_bytes(b"sentinel")
        q = subprocess.run([editor, *flags, "--set-rpath", "$ORIGIN/providers",
                            "--output", result, source_dir / f"{name}.so"], capture_output=True)
        row = {"exit": q.returncode, "stdout": q.stdout.decode(), "stderr": q.stderr.decode()}
        if q.returncode == 0:
            guest = subprocess.run([sys.executable, "-c",
                "import ctypes,sys;d=ctypes.CDLL(sys.argv[1]);print(d.answer(),d.second_need())",
                result], capture_output=True, text=True)
            dynamic = subprocess.check_output(["readelf", "-dW", result], text=True)
            row.update(guest=[guest.returncode, guest.stdout.strip(), guest.stderr],
                       path=[l.strip() for l in dynamic.splitlines() if "PATH" in l],
                       sha=hashlib.sha256(result.read_bytes()).hexdigest())
        results[f"{name}-{mode}"] = row
(output_dir / "report.json").write_text(json.dumps(results,indent=2))
