"""Compare package editor entry points on original, geometric and unreadable import metadata."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def cases(source):
    yield "original", source
    larger = bytearray(source)
    assert struct.unpack_from("<I", larger, 168)[0] == 292
    struct.pack_into("<I", larger, 168, 293)
    yield "RW memory size 293", larger
    for tag, name in [(23, "JMPREL"), (0x6ffffff0, "VERSYM")]:
        data = bytearray(source)
        field, = [i for i in range(0x544, 0x544 + 240, 8)
                  if struct.unpack_from("<I", data, i)[0] == tag]
        data[field + 7] = 255
        yield name, data


def run(root, original, editor):
    src, dst = root / "original", root / "result"
    for name, data in cases(original):
        src.write_bytes(data)
        for grouped in (False, True):
            dst.write_bytes(b"unchanged")
            flags = ["--set-os-abi", "Linux"] if grouped else []
            cmd = [editor, *flags, "--set-rpath", "a" * 12, "--output", dst, src]
            result = subprocess.run(cmd, capture_output=True)
            out = dst.read_bytes()
            refused = name == "JMPREL" or (name == "VERSYM" and grouped)
            assert result.returncode == int(refused) and src.read_bytes() == data
            if refused:
                assert out == b"unchanged" and b"inaccessible i386 relocation memory" in result.stderr
            else:
                assert len(out) == 11424 and not result.stderr
                assert subprocess.check_output([editor, "--print-rpath", dst]).strip() == b"a" * 12
            yield dict(source=name, grouped=grouped, exit=result.returncode,
                       stderr=result.stderr.decode(), size=len(out), output=hashlib.sha256(out).hexdigest())


if __name__ == "__main__":
    original = subprocess.check_output(["git", "show", "2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"])
    assert hashlib.sha256(original).hexdigest() == "abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
    with tempfile.TemporaryDirectory() as folder:
        report = {hashlib.sha256(Path(e).read_bytes()).hexdigest(): list(run(Path(folder), original, e))
                  for e in sys.argv[1:]}
    results = list(report.values())
    assert all(one == results[0] for one in results)
    print(json.dumps(report, indent=2))
