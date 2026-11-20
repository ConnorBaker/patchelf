"""Construct controls from the ordinary no-spare source and its public shared RUNPATH output."""
import argparse
import hashlib
import struct
from pathlib import Path

def dynamic_values(data, values):
    phoff = struct.unpack_from("<Q", data, 32)[0]
    phnum = struct.unpack_from("<H", data, 56)[0]
    for i in range(phnum):
        ph = struct.unpack_from("<IIQQQQQQ", data, phoff + 56*i)
        if ph[0] == 2:
            seen = set()
            for at in range(ph[2], ph[2]+ph[5], 16):
                tag = struct.unpack_from("<Q", data, at)[0]
                if tag == 0:
                    break
                if tag in values:
                    assert tag not in seen
                    struct.pack_into("<Q", data, at+8, values[tag])
                    seen.add(tag)
            assert seen == values.keys()
            return
    raise ValueError("Source has no PT_DYNAMIC")

def emit(original, middle, output):
    assert hashlib.sha256(original).hexdigest() == "a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635"
    assert hashlib.sha256(middle).hexdigest() == "92e89542b0aed9cd2b74f48fcc56fc869f3bff84ee2f5eddcf4fed5e025c1795"
    output.mkdir(parents=True, exist_ok=True)
    for name, off, ordinal in [("outside", 1080, 42), ("extreme", 1080, 2**30), ("relative", 912, 2**30)]:
        data = bytearray(original)
        struct.pack_into("<I", data, off+12, ordinal)
        (output / (name+".elf")).write_bytes(data)
    for name, address, offset in [("got", 130992, 65456), ("pht", 80, 80)]:
        data = bytearray(original)
        dynamic_values(data, {2:24, 23:address})
        (output / (name+".elf")).write_bytes(data)
        struct.pack_into("<II", data, offset+8, 257, 42)
        (output / (name+"-abs.elf")).write_bytes(data)
    for name, address in [("shift", 130128), ("terminator", 130488)]:
        data = bytearray(middle)
        dynamic_values(data, {2:24, 23:address})
        (output / (name+".current")).write_bytes(data)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for name in ["original", "middle", "output"]:
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    emit(args.original.read_bytes(), args.middle.read_bytes(), args.output)
