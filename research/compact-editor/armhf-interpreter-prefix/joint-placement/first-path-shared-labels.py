"""Prepare two official AMD64 derivatives with separate or co-located ELF name roots."""
import argparse
import runpy
import struct
from pathlib import Path

symbols = runpy.run_path(str(Path(__file__).with_name("symbol-relocations.py")))


def prepare(source, destination):
    data, width, endian, shoff, stride, _, named = symbols["table"](source)
    assert width == 8 and endian == "<" and len(named) == 38
    idx, pool = named[".dynstr"]
    _, names = named[".shstrtab"]
    _, dynamic = named[".dynamic"]
    original = data[pool[4]:pool[4]+pool[5]]
    labels = data[names[4]:names[4]+names[5]]
    pos = len(data)
    va = 0x800000 + pos
    payload = original + labels
    image = bytearray(data + payload)
    phoff, = struct.unpack_from("<Q", data, 32)
    stride_ph, count_ph = struct.unpack_from("<HH", data, 54)
    last = phoff + (count_ph-1)*stride_ph
    assert struct.unpack_from("<I", data, last)[0] == 0x6474e551  # PT_GNU_STACK
    struct.pack_into("<IIQQQQQQ", image, last, 1, 4, pos, va, va, len(payload), len(payload), 0x200000)
    struct.pack_into("<QQQ", image, shoff+idx*stride+16, va, pos, len(payload))
    _, symbol_value = symbols["static_symbol"](data, width, endian, named, ".dynstr")
    struct.pack_into("<Q", image, symbol_value, va)
    for at in range(dynamic[4], dynamic[4]+dynamic[5], 16):
        tag, = struct.unpack_from("<Q", data, at)
        if tag == 0:
            break
        if tag in (5, 10):
            struct.pack_into("<Q", image, at+8, va if tag == 5 else len(payload))

    destination.mkdir(parents=True, exist_ok=True)
    for name in ("separate", "shared"):
        if name == "shared":
            struct.pack_into("<H", image, 62, idx)
            for ordinal, row in named.values():
                if row[0]:
                    struct.pack_into("<I", image, shoff+ordinal*stride, len(original)+row[0])
        target = destination / name
        target.write_bytes(image)
        target.chmod(0o755)
        assert list(symbols["table"](target)[-1]) == list(named)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("destination", type=Path)
    args = cli.parse_args()
    prepare(args.source, args.destination)
