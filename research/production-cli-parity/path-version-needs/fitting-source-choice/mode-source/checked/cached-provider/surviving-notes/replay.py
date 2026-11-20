"""Run with the cached CLI, the package request file, the editor, and Lean with its imports."""
import argparse
import hashlib
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

parser = argparse.ArgumentParser(description=__doc__)
for arg in ("original", "request", "editor", "lean"):
    parser.add_argument(arg, type=Path)
a = parser.parse_args()
input_bytes = a.original.read_bytes()
assert hashlib.sha256(input_bytes).hexdigest() == "3f5d7fd71ea1e6773abda8364c47a3d81629e0593310fb84d2e5596a8927ef25"
note = Path(__file__).resolve().with_name("CheckNotes.lean")
def row(i):
    return 64+i*56
def occurrences(b):
    n = struct.unpack_from("<H", b, 56)[0]
    result = []
    for i in range(n):
        kind, _, off, _, _, length, _, _ = struct.unpack_from("<IIQQQQQQ", b, row(i))
        if kind == 4:
            result.append((i, b[off:off+length]))
    return result
with TemporaryDirectory() as tmp:
    base = Path(tmp)
    for separate in (False, True):
        src = bytearray(input_bytes)
        src[row(2):row(3)] = src[row(14):row(15)]
        if separate:
            off = struct.unpack_from("<Q", src, row(14)+8)[0]
            assert src[0x5000:0x5020] == bytes([90])*32
            src[0x5000:0x5020] = src[off:off+32]
            src[0x5000+12] = ord("X")
            for field in (8, 16, 24):
                struct.pack_into("<Q", src, row(2)+field, 0x5000)
        source, output = base/"original", base/"edited"
        source.write_bytes(src)
        subprocess.run([a.editor, "--force-rpath", "--set-rpath", a.request.read_text(),
                        "--output", output, source], check=True)
        emitted = bytearray(output.read_bytes())
        old, new = occurrences(src), occurrences(emitted)
        assert [i for i,_ in old] == [2,11,14] and [i for i,_ in new] == [2,12]
        assert [b for _,b in new] == [old[0][1],old[2][1]]
        changed = base/"swapped"
        emitted[row(2):row(3)], emitted[row(12):row(13)] = emitted[row(12):row(13)], emitted[row(2):row(3)]
        changed.write_bytes(emitted)
        lines = subprocess.check_output([a.lean, "--run", note, source, output, changed], text=True).splitlines()
        assert "Except.ok ()" in lines[0]
        expected = "cache edit changes another mapped NOTE" if separate else "Except.ok ()"
        assert expected in lines[1], lines
        print("separate" if separate else "shared", [i for i,_ in new], expected)
