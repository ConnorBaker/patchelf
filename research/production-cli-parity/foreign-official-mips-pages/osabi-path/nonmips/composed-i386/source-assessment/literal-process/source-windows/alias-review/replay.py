"""Run with the source-windows Lean imports on LEAN_PATH and pinned lean on PATH."""
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
src = subprocess.check_output(["git", "-C", here, "show", "2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"])
assert hashlib.sha256(src).hexdigest() == "abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
with tempfile.TemporaryDirectory() as temp:
    root = Path(temp)
    (root / "original").write_bytes(src)
    for offset in [7, 8, 1436, 1440]:
        buf = bytearray(src)
        vaddr = 0x8048000 + offset + (4096 if offset >= 1336 else 0)
        struct.pack_into("<8I", buf, 244, 0x60000042, offset, vaddr, vaddr, 1, 1, 4, 1)
        (root / str(offset)).write_bytes(buf)
    for module, log in [("Review", "control"), ("Literal", "literal")]:
        run = subprocess.run(["lean", "-DwarningAsError=true", str(here / (module + ".lean"))],
                             capture_output=True, env=dict(os.environ, REVIEW_DIR=temp), check=True)
        assert run.stdout.decode() == (here / (log + ".log")).read_text(), (run.stdout, run.stderr)
