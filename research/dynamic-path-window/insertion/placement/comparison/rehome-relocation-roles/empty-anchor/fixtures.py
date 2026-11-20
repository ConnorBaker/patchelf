"""Generate identical independent ELF inputs for anchor and mapped-slot tests."""
import argparse
import hashlib
import runpy
import struct
from pathlib import Path

dynamic_values = runpy.run_path(str(Path(__file__).resolve().parents[1] / "fixtures.py"))["dynamic_values"]
ORIGINAL = "a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635"


def emit(original, dest):
    assert hashlib.sha256(original).hexdigest() == ORIGINAL
    dest.mkdir(parents=True, exist_ok=True)
    page = bytearray(original)
    for off, vals in [(128, [57344, 122880, 122880, 8224, 8232]),
                      (408, [57344, 122880, 122880, 8192, 8192])]:
        struct.pack_into("<QQQQQ", page, off, *vals)
    for delta in [0, 1, 400, 416, 432]:
        data = bytearray(page)
        dynamic_values(data, {2: 0, 23: 122880 + delta})
        (dest / f"empty-{delta}.elf").write_bytes(data)
    for delta in [-24, -4, 0]:
        data = bytearray(original)
        ordinal = 100000
        address = 536 + ordinal * 24
        struct.pack_into("<IIQQQQQQ", data, 64 + 56*3, 1, 4, 64544 + delta, address, address, 24, 24, 1)
        struct.pack_into("<I", data, 1080+12, ordinal)
        (dest / f"slot-{delta}.elf").write_bytes(data)


def duplicate(middle, delta):
    data = bytearray(middle)
    address = 122881 + delta
    struct.pack_into("<IIQQQQQQ", data, 64 + 56*3, 1, 4, 1700, address, address, 0, 0, 1)
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    emit(args.original.read_bytes(), args.output)
