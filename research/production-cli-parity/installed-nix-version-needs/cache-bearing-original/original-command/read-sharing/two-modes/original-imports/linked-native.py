"""Replay the linked VERNEED cases using the pinned cached Nix CLI and native editor."""
import hashlib
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

source, request, editor = map(Path, sys.argv[1:])
original = source.read_bytes()
text = request.read_bytes()
assert hashlib.sha256(original).hexdigest() == "3f5d7fd71ea1e6773abda8364c47a3d81629e0593310fb84d2e5596a8927ef25"
assert hashlib.sha256(text).hexdigest() == "c36837d1324ee97990091d801d159e5ca04991f9dd750273af7f709ed1085d32"
with editor.open("rb") as f:
    assert hashlib.file_digest(f, "sha256").hexdigest() == "3c28a4889355e318c6c6ce2c9ed8bd245cb71192e475d34278cb7f28d50fa3da"

cases = [
    ("original", [], "ec09cdeb33e65a1e9f7adc02a499fd29cdccd8d9167d9d077f772a66d799a375"),
    ("zero parents", [(8388780, 0)], "f90124ba01e8ce2af2d631f51554b05efb9a32dcfb39e5792326b76f3e7d1ad1"),
    ("zero parents, missing pool", [(8388780, 0), (8388776, 255)], None),
    ("zero parents, wrong pool kind", [(8388780, 0), (8388776, 0)], None),
    ("first provider beyond pool", [(71400, 196855)], None),
    ("first provider empty", [(71400, 0)], "7305a7e30483d0102c00235466c8e19e0d44d0bb04e14f2a6eaa87d0373a4021"),
]
with tempfile.TemporaryDirectory(prefix="patchelf-linked-control-") as tmp:
    src = Path(tmp) / "source"
    dest = Path(tmp) / "result"
    for label, edits, expected in cases:
        data = bytearray(original)
        for field, value in edits:
            struct.pack_into("<I", data, field, value)
        src.write_bytes(data)
        dest.write_bytes(b"sentinel")
        result = subprocess.run([editor, "--set-rpath", text.decode(), "--output", dest, src], capture_output=True)
        assert src.read_bytes() == data
        if expected is None:
            assert result.returncode == 1 and dest.read_bytes() == b"sentinel"
            assert result.stderr.strip() == b"patchelf: short spelling requires bounded supported consumers"
        else:
            assert result.returncode == 0 and hashlib.sha256(dest.read_bytes()).hexdigest() == expected
        print(label, result.returncode, flush=True)
