"""Produce a bounded AArch64 layout control from the frozen original ELF."""
import argparse
import struct
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--start", type=int, default=57344)
    parser.add_argument("--zero-prefix", type=int)
    parser.add_argument("--dynamic-alignment", type=int)
    parser.add_argument("--pool-alignment", type=int)
    args = parser.parse_args()
    data = bytearray(args.original.read_bytes())
    assert data[:6] == b"\x7fELF\x02\x01"
    phoff, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    assert stride == 56
    changed = []
    for index in range(count):
        row = phoff + index * stride
        tag, flags, offset, address, physical, size, memory = struct.unpack_from("<II5Q", data, row)
        if (tag, flags) != (1, 6) and tag != 0x6474e552:
            continue
        assert offset == 64976 and address == 130512 and args.start <= offset
        delta = offset - args.start
        assert not any(data[args.start:offset])
        struct.pack_into("<5Q", data, row + 8, args.start, address - delta,
                         physical - delta, size + delta, memory + delta)
        changed.append(index)
    assert changed == [1, 6]
    if args.zero_prefix is not None:
        mark = args.start + args.zero_prefix
        assert 0 <= args.zero_prefix and mark < 64976 and data[mark] == 0
        data[mark] = 0x7e
    if args.dynamic_alignment is not None or args.pool_alignment is not None:
        shoff, = struct.unpack_from("<Q", data, 40)
        stride, count = struct.unpack_from("<HH", data, 58)
        assert stride == 64
        dynamic, = (shoff + i * stride for i in range(count)
                    if struct.unpack_from("<I", data, shoff + i * stride + 4)[0] == 6)
        pool_index, = struct.unpack_from("<I", data, dynamic + 40)
        for row, alignment in [(dynamic, args.dynamic_alignment),
                               (shoff + pool_index * stride, args.pool_alignment)]:
            if alignment is not None:
                struct.pack_into("<Q", data, row + 48, alignment)
    args.output.write_bytes(data)


if __name__ == "__main__":
    main()
