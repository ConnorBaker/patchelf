"""Run with the original trailing fixture, package world, editor and a fresh directory."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

source, world, editor, work = [Path(a).resolve() for a in sys.argv[1:]]
work.mkdir()
original = source.read_bytes()
assert hashlib.sha256(original).hexdigest() == "c758cbaef27e46916f74eb95a39fa9c816c3e058e820777ac47dfa338eebb382"
base = struct.unpack_from("<Q", original, 32)[0]
stride, count = struct.unpack_from("<HH", original, 54)
[header] = [base + i * stride for i in range(count)
            if struct.unpack_from("<I", original, base + i * stride)[0] == 0x6ffea000]
offset, va, pa, size, mem = struct.unpack_from("<5Q", original, header + 8)
result = []
for shift in range(9):
    case = bytearray(original)
    struct.pack_into("<5Q", case, header + 8, offset-shift, va-shift, pa-shift, size+shift, mem+shift)
    f = work / f"source-{shift}"
    out = work / f"removed-{shift}"
    f.write_bytes(case)
    f.chmod(0o755)
    out.write_bytes(b"SENTINEL")
    def run(*cmd):
        p = subprocess.run(cmd, cwd=world, capture_output=True, text=True)
        return [p.returncode, p.stdout.strip(), p.stderr.strip()]
    before = run(f, "--version")
    assert before[:2] == [0, "apt 9.7.6 (arm64)"]
    status = run(editor, "--remove-rpath", "--output", out, f)
    row = {"overlap_with_tag_in_bytes": shift, "source_guest": before, "remove": status}
    if shift < 8:
        assert status[0] == 0
        got = out.read_bytes()
        changes = [i for i, (a,b) in enumerate(zip(case, got, strict=True)) if a != b]
        assert changes == [offset-8] and got[offset-8] == 0
        assert got[offset-shift:offset+size] == case[offset-shift:offset+size]
        out.chmod(0o755)
        row["output_guest"] = run(out, "--version")
        assert row["output_guest"][:2] == [0, "apt 2.8.4 (arm64)"]
        row["changed"] = changes
    else:
        assert status[0] != 0 and out.read_bytes() == b"SENTINEL"
    result.append(row)
print(json.dumps(result, indent=2))
