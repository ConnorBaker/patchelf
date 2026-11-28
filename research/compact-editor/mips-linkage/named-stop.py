"""Compare public ADDs on an ELF64 glibc DSO whose next stop has an original byte reader."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "editor/tests"))
from comparison import sections

ROW = struct.Struct("<QQ")


def stop(data):
    _, _, rows = sections(data)
    index, = (i for i, row in enumerate(rows) if row[1] == 6)
    dynamic = rows[index]
    pos, size = dynamic[4:6]
    ordinal = next(i for i, row in enumerate(ROW.iter_unpack(data[pos:pos + size])) if row[0] == 0)
    return rows, index, pos + ROW.size * ordinal


def enroll(data, rows, index, va):
    for kind in (2, 11):
        sym, = (r for r in rows if r[1] == kind)
        names = rows[sym[6]][4]
        for pos in range(sym[4], sym[4] + sym[5], sym[9]):
            start = names + struct.unpack_from("<I", data, pos)[0]
            if data[start:data.index(0, start)] == b"buf":
                assert data[pos + 4] % 16 == 1
                struct.pack_into("<HQQ", data, pos + 6, index, va, 1)
                break
        else:
            raise AssertionError("missing buf symbol")


def guest(path, value):
    code = """import ctypes, sys
dso = ctypes.CDLL(sys.argv[1])
assert ctypes.c_ubyte.in_dll(dso, 'buf').value == int(sys.argv[2])
assert dso.main(0, None) == 0
"""
    assert subprocess.check_output([sys.executable, "-c", code, path, str(value)]) == b"Hello World\n"


def check(work, src, tools, old, spare, held):
    data = bytearray(src.read_bytes())
    rows, index, pos = stop(data)
    assert ROW.unpack_from(data, pos + ROW.size)[0] == 0
    ROW.pack_into(data, pos, 0, old)
    ROW.pack_into(data, pos + ROW.size, 0, spare)
    watched = 0
    if held is not None:
        va = rows[index][3] + pos - rows[index][4] + ROW.size + 8 + held
        enroll(data, rows, index, va)
        watched = data[pos + ROW.size + 8 + held]
    source, dest = work / "input", work / "output"
    source.write_bytes(data)
    guest(source, watched)
    for role, tool in tools.items():
        dest.write_bytes(b"sentinel")
        result = subprocess.run([tool, "--add-needed", "libc.so.6", "--output", dest, source],
                                capture_output=True)
        if role == "broader" and held == 0 and old != spare:
            assert result.returncode == 1 and b"DYNAMIC prefix changes a retained reader" in result.stderr
            assert dest.read_bytes() == b"sentinel"
            print(role, "source", (old, spare), "byte", held, "refused with destination retained")
            continue
        assert result.returncode == 0, result.stderr
        out = dest.read_bytes()
        _, _, last = stop(out)
        assert ROW.unpack_from(out, last) == (0, spare if role == "selected" else old)
        assert subprocess.check_output([tool, "--print-needed", dest]) == b"libc.so.6\nlibc.so.6\n"
        guest(dest, watched)
        print(role, "source", (old, spare), "byte", held, "new stop", ROW.unpack_from(out, last))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--selected", type=Path, default=ROOT / "theory/.lake/build/bin/patchelf-theory")
    p.add_argument("--broader", type=Path, default=ROOT / "editor/.lake/build/bin/patchelf")
    args = p.parse_args()
    with TemporaryDirectory(prefix="elf-named-stop-") as tmp:
        work = Path(tmp)
        src = work / "simple.so"
        subprocess.run(["cc", "-fPIC", "-O2", "-g", "-Wl,--disable-new-dtags", "-shared", "-L.",
                        "-Wl,-z,noexecstack", "tests/simple.c", "-o", src], check=True, cwd=ROOT)
        for old, spare, held in [(0, 0, None), (73, 211, None), (211, 73, None),
                                 (73, 211, 0), (73, 211, 1)]:
            check(work, src, {"selected": args.selected, "broader": args.broader}, old, spare, held)
