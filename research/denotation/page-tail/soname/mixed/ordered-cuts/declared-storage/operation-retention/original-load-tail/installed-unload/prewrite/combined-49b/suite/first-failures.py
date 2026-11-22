"""Replay the four exact stopped calls against the selected and candidate binaries."""
import argparse
import gzip
import hashlib
import json
import subprocess
import tempfile
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("selected", type=Path)
p.add_argument("candidate", type=Path)
args = p.parse_args()
here = Path(__file__).resolve().parent
records = json.loads((here / "first-failures.json").read_text())
for case, rec in records.items():
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        src = root / "source"
        src.write_bytes(gzip.decompress((here / (case + ".elf.gz")).read_bytes()))
        dst = root / "target"
        argv = list(rec["argv"])
        argv[-1] = str(src)
        argv[argv.index("--output") + 1] = str(dst)
        for name, editor in vars(args).items():
            dst.write_bytes(b"sentinel")
            before = dst.stat().st_mtime_ns
            result = subprocess.run([editor.resolve(), *argv], capture_output=True)
            expected = rec[name]
            assert (result.returncode, result.stdout.decode(), result.stderr.decode()) == (
                expected["rc"], expected["stdout"], expected["stderr"])
            assert hashlib.sha256(dst.read_bytes()).hexdigest() == expected["sha"]
            if expected["sentinel"]:
                assert dst.stat().st_mtime_ns == before
            assert hashlib.sha256(src.read_bytes()).hexdigest() == rec["source"]
        print(case)
