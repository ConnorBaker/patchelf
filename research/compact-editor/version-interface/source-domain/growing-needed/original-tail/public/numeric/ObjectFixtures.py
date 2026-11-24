"""Add two one-byte symbol subscribers to private copies of the supplied wheel intermediates."""
from pathlib import Path
import struct
import sys

for case in sorted(Path(sys.argv[1]).iterdir()):
    original = (case / "mid.so").read_bytes()
    edited = (case / "seq.so").read_bytes()
    assert original[:6] == b"\x7fELF\x02\x01"
    section_base = struct.unpack_from("<Q", original, 40)[0]
    stride, count = struct.unpack_from("<HH", original, 58)
    rows = [struct.unpack_from("<IIQQQQIIQQ", original, section_base + i * stride) for i in range(count)]
    symbols = next(r for r in rows if r[1] == 2)
    strings = rows[symbols[6]]
    dynamic = next(r for r in rows if r[1] == 6)
    def name(i):
        offset = strings[4] + struct.unpack_from("<I", original, i)[0]
        return original[offset:original.index(0, offset)]
    record = next(i for i in range(symbols[4], symbols[4] + symbols[5], 24) if name(i) == b"_DYNAMIC")
    changed = next(i for i in range(dynamic[4], dynamic[4] + dynamic[5]) if original[i] != edited[i])
    for label, pos in [("admit", dynamic[4]), ("change", changed)]:
        source = bytearray(original)
        struct.pack_into("<QQ", source, record + 8, dynamic[3] + pos - dynamic[4], 1)
        (case / (label + ".so")).write_bytes(source)
