"""Run on native AArch64 with the position fixtures, apt world, editor, and fresh directory."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

fixtures, world, editor, work = [Path(a).resolve() for a in sys.argv[1:]]
work.mkdir()
opaque = b"opaque\x00\xffapp\n"
results = []


def run(*args):
    p = subprocess.run(args, cwd=world, text=True, capture_output=True, timeout=20)
    return [p.returncode, p.stdout.strip(), p.stderr.strip()]


for pos in ("trailing", "two-trailing", "interposed"):
    base = (fixtures / pos).read_bytes()
    witness = (fixtures / (pos + "-required")).read_bytes()
    assert len(base) == len(witness) == 67752
    for hole in (False, True):
        for trailer in (False, True):
            def application_bytes(body):
                data = bytearray(body)
                if hole:
                    assert data[20000:20000 + len(opaque)] == bytes(len(opaque))
                    data[20000:20000 + len(opaque)] = opaque
                return data + (opaque if trailer else b"")
            src = work / f"{pos}-{hole}-{trailer}"
            dst = src.with_suffix(".out")
            src.write_bytes(application_bytes(base))
            src.chmod(0o755)
            before = run(src, "--version")
            assert before[:2] == [0, "apt 9.7.6 (arm64)"]
            status = run(editor, "--remove-rpath", "--output", dst, src)
            assert status[0] == 0 and dst.read_bytes() == application_bytes(witness)
            readback = run(editor, "--print-rpath", dst)
            assert readback[:2] == [0, ""]
            dst.chmod(0o755)
            after = run(dst, "--version")
            assert after[:2] == [0, "apt 2.8.4 (arm64)"]
            results.append(dict(position=pos, hole=hole, trailer=trailer,
                                original=hashlib.sha256(src.read_bytes()).hexdigest(),
                                removed=hashlib.sha256(dst.read_bytes()).hexdigest(),
                                source_guest=before, command=status, print=readback, guest=after))
print(json.dumps(results, indent=2))
