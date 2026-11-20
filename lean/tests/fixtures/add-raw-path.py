"""Append an ordinary argument to an existing ELF path containing arbitrary bytes."""
import sys
import os
from pathlib import Path
import struct
import subprocess
import tempfile

tool = Path(os.environ["PATCHELF_BIN"]).resolve()
oracle = Path(os.environ.get("PATCHELF_C_BIN", "/missing")).resolve()
tools = [tool] + ([oracle] if oracle.is_file() else [])
repo = Path(__file__).resolve().parents[3]
old = b"rel\xff:tail\xfe"

def run(*args, check=True):
    return subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=check)

def dynamic(data):
    endian = "<" if data[5] == 1 else ">"
    wide = data[4] == 2
    h = struct.unpack_from(endian + ("16sHHIQQQIHHHHHH" if wide else "16sHHIIIIIHHHHHH"), data)
    sh = [struct.unpack_from(endian + ("IIQQQQIIQQ" if wide else "IIIIIIIIII"), data,
                             h[6] + i*h[11]) for i in range(h[12])]
    table = next(x for x in sh if x[1] == 6)
    pool = sh[table[6]]
    fmt = endian + ("QQ" if wide else "II")
    strings = data[pool[4]:pool[4]+pool[5]]
    rows = []
    for pos in range(table[4], table[4]+table[5], struct.calcsize(fmt)):
        tag, value = struct.unpack_from(fmt, data, pos)
        if not tag:
            return rows, pos, fmt
        if tag in (14, 15, 29):
            rows.append((tag, value, strings[value:strings.index(0, value)], pos))
    raise AssertionError("missing DT_NULL")

def paths(file):
    return [(tag, text) for tag, _, text, _ in dynamic(file.read_bytes())[0] if tag in (15, 29)]

with tempfile.TemporaryDirectory() as root:
    os.chdir(root)
    Path("main.c").write_text("int answer(void) { return 47; }")
    def library(name, path):
        args = [] if path is None else [b"-Wl,--enable-new-dtags,-rpath," + path]
        run(os.environ.get("CC", "cc"), "-shared", "-fPIC", *args, "-Wl,-soname,other",
            "-o", name, "main.c")
        return Path(name)
    single = library("single", old)
    empty = library("empty", b"")
    absent = library("absent", None)
    data = bytearray(single.read_bytes())
    rows, stop, fmt = dynamic(data)
    off = next(value for tag, value, _, _ in rows if tag == 14)
    struct.pack_into(fmt, data, stop, 15, off)
    duplicate = Path("duplicate")
    duplicate.write_bytes(data)
    out = Path("output")
    fixtures = [(single,"extra",False,[(29,old+b":extra")]), (single,"",False,[(29,old+b":")]),
                (single,"extra",True,[(15,old+b":extra")]), (empty,"extra",False,[(29,b"extra")]),
                (empty,"",True,[(15,b"")]), (absent,"extra",False,[(29,b"extra")]), (absent,"",False,[]),
                (duplicate,"x",False,[(29,old+b":x"),(15,old+b":x")]),
                (duplicate,"x",True,[(15,old+b":x"),(15,b"other")])]
    for exe in tools:
        for source, arg, force, expected in fixtures:
            initial = source.read_bytes()
            run(exe, *(["--force-rpath"] if force else []), "--add-rpath", arg, "--output", out, source)
            assert paths(out) == expected, (source, arg, force, expected, paths(out))
            assert source.read_bytes() == initial
        run(sys.executable, "-c", "import ctypes,sys; assert ctypes.CDLL(sys.argv[1]).answer() == 47", out.resolve())
    out.write_bytes(single.read_bytes())
    run(tool, "add-rpath", "extra", out)
    assert paths(out) == [(29, old+b":extra")]

    # A new occurrence and an append to an existing foreign path both retain raw bytes.
    foreign = repo/"tests/no-rpath-prebuild/no-rpath-s390"
    for exe in tools:
        run(exe, "--add-rpath", "here", "--output", out, foreign)
        assert paths(out) == [(29,b"here")]
    foreign = repo/"tests/endianness/ppc64/main"
    data = bytearray(foreign.read_bytes())
    [(_,original)] = paths(foreign)
    data[data.index(original)] = 255
    modified = Path("foreign-raw")
    modified.write_bytes(data)
    for exe in tools:
        run(exe, "--add-rpath", "tail", "--output", out, modified)
        assert paths(out) == [(29,b"\xff"+original[1:]+b":tail")]
        assert modified.read_bytes() == data
    # Preserve old character and terminator addresses for other consumers.
    run(tool, "--add-rpath", "tail", "--output", out, modified)
    old_start = data.index(b"\xff"+original[1:])
    old_bytes = data[old_start:old_start+len(original)+1]
    assert out.read_bytes()[old_start:old_start+len(old_bytes)] == old_bytes
