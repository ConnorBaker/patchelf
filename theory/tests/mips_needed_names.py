"""Run with patchelf-theory and tests/main from a GNU MIPSel upstream test build.
Alternatively gunzip the "Original MIPSel package" source.gz linked in LEAN-ELF.md.
"""
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

from named_dependency import directory, dynamic, needed_names, string
from needed_wire import run

FOO, LIBC = b"libfoo.so", b"libc.so.6"


def split_names(data):
    assert data[4:6] == b"\x01\x01" and struct.unpack_from("<H", data, 18) == (8,)
    _, sections, shoff, stride, labels = directory(data)
    dyn, = (s for s in sections if s[1] == 6)
    table = sections[dyn[6]]
    assert string(data, labels + table[0]) == b".dynstr"
    rows = dynamic(data, dyn[4], dyn[5])
    foo, libc = (v for t, v in rows if t == 1)
    path, = (v for t, v in rows if t == 15)
    pool = table[4]
    assert string(data, pool + foo) == FOO and string(data, pool + libc) == LIBC
    assert data[pool + path:pool + table[5]] == b"/nonexistent\0"
    data[pool + path:pool + table[5]] = b"/x\0" + LIBC + b"\0"
    shadow = data[pool:pool + table[5]]
    shadow[foo:foo + len(FOO)] = LIBC
    shadow[libc:libc + len(LIBC)] = FOO
    # Point the existing version requirement at libc in both tables.
    verneed, = (s for s in sections if s[1] == 0x6ffffffe)
    assert struct.unpack_from("<I", data, verneed[4] + 4) == (libc,)
    struct.pack_into("<I", data, verneed[4] + 4, path + len(b"/x\0"))

    # Preserve every original section link. Only the appended table is named .dynstr.
    assert stride == 40 and shoff + stride * len(sections) == len(data)
    struct.pack_into("<I", data, shoff + stride * dyn[6], table[0] + 1)
    struct.pack_into("<H", data, 48, len(sections) + 1)
    data.extend(struct.pack("<10I", table[0], 3, 0, 0, len(data) + stride, len(shadow), 0, 0, 1, 0))
    return data + shadow


def debugger_target(file):
    data = file.read_bytes()
    programs, _, _, _, _ = directory(data)
    segment, = (p for p in programs if p[0] == 2)
    rows = dynamic(data, segment[2], segment[5])
    absolute, = (v for t, v in rows if t == 0x70000016)
    relative, = ((segment[3] + 8 * i + v) % 2**32 for i, (t, v) in enumerate(rows) if t == 0x70000035)
    assert absolute == relative
    return absolute


def check(tool, main, root):
    src = root / "split"
    src.write_bytes(split_names(bytearray(main.read_bytes())))
    assert needed_names(src) == ([LIBC, FOO], [FOO, LIBC], [FOO, LIBC])
    target = debugger_target(src)
    query = "--print-needed"
    first, printed, repeat = (root / name for name in ("first", "printed", "repeat"))
    for before, after, prints, expected in [
        (src, first, [], b""), (src, printed, [query], LIBC + b"\n" + FOO + b"\n"),
        (first, repeat, [query], LIBC + b"\n"),
    ]:
        assert run(tool, *prints, "--remove-needed", FOO.decode(), "--output", after, before).stdout == expected
        assert needed_names(after) == ([LIBC], [LIBC], [LIBC])
        assert b"File: libc.so.6" in run("readelf", "-VW", after).stdout
        assert debugger_target(after) == target
        assert run(tool, query, after).stdout == LIBC + b"\n"
    assert first.read_bytes() == printed.read_bytes()


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]), Path(tmp))
