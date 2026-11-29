"""An empty section label's lookahead and a shared path have different owners.

Run with a selected patchelf and the native upstream tests/libshared-rpath.so.
"""
import struct
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from named_dependency import directory, dynamic, run, string


def originals(stock):
    data = bytearray(stock.read_bytes())
    if data[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<H", data, 18)[0] != 183:
        print("requires the native AArch64 upstream shared-rpath DSO", file=sys.stderr)
        raise SystemExit(77)
    programs, sections, headers, stride, labels = directory(data)
    dyn, = (s for s in sections if s[1] == 6)
    sym, = (s for s in sections if s[1] == 11)
    pool = sections[dyn[6]]
    fields = dynamic(data, dyn[4], dyn[5])
    index, = (v for t, v in fields if t in (15, 29))
    old = b"a_symbol_name\0"
    assert data[pool[4]+index-1:pool[4]+index+len(old)] == b"\0" + old
    label_size, = (s[5] for s in sections if s[1] == 3 and s[4] == labels)

    # Extend the first LOAD into its zero padding. Put the section labels and an
    # independent copy of the export name in the new bounded dynamic string table.
    load, = (p for p in programs if p[0] == 1 and p[2] == p[3] == 0)
    origin = load[5]
    merged = data[pool[4]:pool[4]+pool[5]] + data[labels:labels+label_size]
    export, = (p for p in range(sym[4], sym[4]+sym[5], sym[9]) if struct.unpack_from("<I", data, p)[0] == index)
    struct.pack_into("<I", data, export, len(merged))
    merged.extend(old)
    assert not any(data[origin:origin+len(merged)+1])
    data[origin:origin+len(merged)] = merged
    struct.pack_into("<H", data, 62, dyn[6])
    for i, section in enumerate(sections[1:], 1):
        struct.pack_into("<I", data, headers+i*stride, pool[5]+section[0])
    for syms in (s for s in sections if s[1] in (2, 11)):
        for pos in range(syms[4], syms[4]+syms[5], syms[9]):
            if data[pos+4] % 16 == 3 and struct.unpack_from("<H", data, pos+6)[0] == dyn[6]:
                value, = struct.unpack_from("<Q", data, pos+8)
                struct.pack_into("<Q", data, pos+8, origin+value-pool[3])
    struct.pack_into("<3Q", data, headers+dyn[6]*stride+16, origin, origin, len(merged))
    phoff, = struct.unpack_from("<Q", data, 32)
    phsize, = struct.unpack_from("<H", data, 54)
    end = origin+len(merged)+1
    struct.pack_into("<2Q", data, phoff+phsize*programs.index(load)+32, end, end)
    for i, (tag, _) in enumerate(fields):
        if tag in (5, 10):
            struct.pack_into("<Q", data, dyn[4]+16*i+8, origin if tag == 5 else len(merged))
    for empty in (0, index-1):
        assert string(data, origin+empty) == b""
        struct.pack_into("<I", data, headers+stride, empty)
        yield bytes(data), origin+index, len(old)


def detached(data, start, length):
    programs, sections, headers, stride, _ = directory(data)
    # Only compare released padding on the common mapped/section pool layout.
    # A writer can retain the pool or reuse the former string for another field.
    dyns = [p for p in programs if p[0] == 2]
    if len(dyns) != 1:
        return False
    fields = dict(dynamic(data, dyns[0][2], dyns[0][5]))
    if not any(s[1] == 3 and (s[3], s[5]) == (fields.get(5), fields.get(10)) and
               any(p[0] == 1 and p[2] <= s[4] and s[4]+s[5] <= p[2]+p[5] and
                   p[3]+s[4]-p[2] == s[3] for p in programs) for s in sections):
        return False
    phoff, = struct.unpack_from("<Q", data, 32)
    phsize, = struct.unpack_from("<H", data, 54)
    used = [(0, 64), (phoff, phsize*len(programs)), (headers, stride*len(sections))]
    used += [(s[4], s[5]) for s in sections if s[1] not in (0, 8)]
    used += [(p[2], p[5]) for p in programs if p[0] not in (0, 1)]
    return not any(size and pos < start+length and start < pos+size for pos, size in used)


def check(command, stock, work):
    guest = """import ctypes as c,sys
d = c.CDLL(sys.argv[1])
c.c_int.in_dll(d, "a_symbol_name").value = 59
print(d.foo())"""
    windows = []
    for data, start, length in originals(stock):
        source, out = work / "source.so", work / "result.so"
        source.write_bytes(data)
        request = "a_very_big_rpath_that_is_larger_than_original"
        assert run(command, "--print-rpath", "--set-rpath", request, "--output", out, source).stdout == b"a_symbol_name\n"
        assert run(command, "--print-rpath", out).stdout == request.encode()+b"\n"
        assert run(sys.executable, "-c", guest, out).stdout == b"59\n"
        result = out.read_bytes()
        if detached(result, start, length):
            windows.append(result[start:start+length])
    if len(windows) == 2:
        assert windows[0] == windows[1], windows


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(tmp))
