"""Derive four compact canonical version tables from the adjacent RUNPATH fixture family."""
from pathlib import Path
import struct
import sys

sources, output = (Path(x).resolve() for x in sys.argv[1:])
output.mkdir()
for name in ("page-00", "page-01", "page-10", "page-11"):
    original = (sources / f"{name}.so").read_bytes()
    result = bytearray(original)
    section_table = struct.unpack_from("<Q", result, 40)[0]
    count = struct.unpack_from("<H", result, 60)[0]
    for index in range(count):
        header = section_table + 64 * index
        if struct.unpack_from("<I", result, header + 4)[0] == 0x6FFFFFFE:
            struct.pack_into("<Q", result, header + 32, 48)
    for offset in (0x20000, 0x30000):
        source = original[offset:offset + 80]
        table = bytearray(source[:16] + source[32:48] + source[64:80])
        struct.pack_into("<I", table, 8, 16)
        struct.pack_into("<I", table, 28, 16)
        result[offset:offset + 48] = table
    (output / f"{name}.so").write_bytes(result)
