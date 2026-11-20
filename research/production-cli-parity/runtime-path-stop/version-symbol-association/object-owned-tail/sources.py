"""Derive the 18 controlled ELF files from the exact archived alias-source.py input."""
import argparse
import hashlib
from pathlib import Path
import struct

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("alias_file", type=Path)
cli.add_argument("out", type=Path)
args = cli.parse_args()
original = args.alias_file.read_bytes()
assert hashlib.sha256(original).hexdigest() == "1c859e55578a233428ea2d84bc05db96b709a3ad44dc0c5bdd27e564d84946b5"
for interpretation in ("declared", "runtime-only", "mapped-same-bytes"):
    dest = args.out / interpretation
    dest.mkdir(parents=True)
    for target, value in (("tail", 0x1ff90), ("pointer", 0x1ff78), ("shifted", 0x1ffa0)):
        for vector in ("equal", "different"):
            elf = bytearray(original)
            if vector == "equal":
                elf[0x2fe:0x308] = elf[0xfe9c:0xfea6]
            symbols = [0x240 + 3 * 24, 0x10040 + 25 * 24]
            address = value
            if interpretation == "runtime-only":
                elf[0x480:0x4f8] = elf[0x240:0x2b8]
                struct.pack_into("<QQ", elf, 64 + 32, 0x4f8, 0x4f8)
                struct.pack_into("<Q", elf, 0xfe90 + 5 * 16 + 8, 0x480)
                symbols = [0x480 + 3 * 24]
            if interpretation == "mapped-same-bytes":
                address += 0x20000
                struct.pack_into("<II6Q", elf, 64 + 5 * 56, 1, 4, 0xfe90, 0x3fe90,
                                 0x3fe90, 0x180, 0x180, 0x10000)
            for offset in symbols:
                elf[offset + 4] = 0x11
                struct.pack_into("<HQQ", elf, offset + 6, 13, address, 8)
            (dest / f"{target}-{vector}.so").write_bytes(elf)
