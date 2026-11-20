"""Check cache construction against the same originally declared section reference."""
import json
import subprocess
import sys
from pathlib import Path
from compare import field, fixture, sha

original, candidate, upstream, work = map(Path, sys.argv[1:])
work.mkdir()
result = {}
for flag in (64, 0):
    src = work / f"source-{flag}.so"
    src.write_bytes(fixture(original.read_bytes(), flag))
    suite = dict(original=field(src.read_bytes()), edits={})
    for who, editor in (("candidate", candidate), ("upstream", upstream)):
        for order in ("default", "keep"):
            out = work / f"{who}-{order}-{flag}.so"
            opts = ["--no-sort"] if order == "keep" else []
            p = subprocess.run([editor, *opts, "--build-resolution-cache", "--output", out, src],
                               capture_output=True, text=True)
            row = dict(status=p.returncode, diagnostic=p.stderr)
            if p.returncode == 0:
                data = out.read_bytes()
                row.update(observed=field(data), sha=sha(data))
            suite["edits"][f"{who}-{order}"] = row
    result[str(flag)] = suite
print(json.dumps(result, indent=2))
