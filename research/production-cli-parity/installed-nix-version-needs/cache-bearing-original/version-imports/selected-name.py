"""Replay single st_name edits on the pinned cache-bearing Nix CLI."""
import argparse
import hashlib
import json
import os
from pathlib import Path
from struct import pack_into
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for key in ["source", "request", "patchelf", "lean", "library"]:
    parser.add_argument("--" + key, required=True, type=Path)
args = parser.parse_args()


def digest(data):
    return hashlib.sha256(data).hexdigest()


original = args.source.read_bytes()
assert digest(original) == "3f5d7fd71ea1e6773abda8364c47a3d81629e0593310fb84d2e5596a8927ef25"
request_bytes = args.request.read_bytes()
assert digest(request_bytes) == "c36837d1324ee97990091d801d159e5ca04991f9dd750273af7f709ed1085d32"
request = request_bytes.decode()
with args.patchelf.open("rb") as executable:
    assert hashlib.file_digest(executable, "sha256").hexdigest() == (
        "3c28a4889355e318c6c6ce2c9ed8bd245cb71192e475d34278cb7f28d50fa3da"
    )

# Symbol 1 (abort) occurs in the linked relocation tables. Symbol 1166 does not.
cases = [("original", 8391504, 1), ("used_no_name", 8391504, 0),
         ("unused_no_name", 8419464, 0), ("used_present_empty", 8391504, 6)]
with tempfile.TemporaryDirectory(prefix="patchelf-selected-name-") as tmp:
    root = Path(tmp)
    reports = []
    sources = []
    for label, offset, index in cases:
        raw = bytearray(original)
        pack_into("<I", raw, offset, index)
        source = root / label
        source.write_bytes(raw)
        sources.append(source)
        output = root / "out"
        output.write_bytes(b"sentinel")
        run = subprocess.run([args.patchelf, "--set-rpath", request, "--output", output, source],
                             capture_output=True)
        assert source.read_bytes() == raw
        assert run.returncode == int(label == "used_no_name")
        assert run.returncode == 0 or output.read_bytes() == b"sentinel"
        reports.append(dict(case=label, index=index, field_offset=offset, exit=run.returncode,
                            error=run.stderr.decode().strip(), destination=digest(output.read_bytes())))
    obs = subprocess.run([args.lean, "-DwarningAsError=true", "--run",
                          Path(__file__).with_name("SelectedName.lean").resolve(), *sources],
                         env=os.environ | {"LEAN_PATH": str(args.library.resolve())},
                         check=True, text=True, capture_output=True).stdout.splitlines()
    assert len(obs) == len(reports) and obs[0].startswith("ok ")
    assert obs[1] == "error missing relocated import name"
    assert obs[0] == obs[2] == obs[3]
    for row, result in zip(reports, obs):
        row["first_mapped_role"] = result
    print(json.dumps(reports, indent=2))
