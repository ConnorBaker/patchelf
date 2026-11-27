"""Check the runtime symbol selected by GLOB_DAT in dependency and path changes."""
import argparse
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace

fixture = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name("path-operand.py"))))


def source(raw, tag, delta, mode):
    data, held = fixture.original(raw, delta, tag)
    ss = fixture.READERS["rows"](data)[1]
    sections = fixture.sections(data, ss)
    rows = fixture.symbol_rows(data, ss, b"witness")
    _, _, table = sections[b".dynsym"]
    row, = [p for p in rows if table[4] <= p < table[4] + table[5]]
    if mode == "static":
        # The unused static symbol claims precisely the opposite byte.
        other, = [p for p in rows if p != row]
        value, = struct.unpack_from("<Q", data, other+8)
        struct.pack_into("<Q", data, other+8, value + 1 - 2*delta)
    elif mode == "mutable":
        _, _, jmp = sections[b".rela.plt"]
        struct.pack_into("<Q", data, jmp[4], table[3] + row - table[4] + 8)
    elif mode == "absolute":
        struct.pack_into("<H", data, row+6, 0xfff1)
    else:
        data[row+4] = data[row+4] & 0xf0 | {"tls": 6, "ifunc": 10}[mode]
    return data, held


def check(root, tool, lake):
    raw = fixture.package(root)
    shutil.copyfile(root/"B/libchoice.so", root/"A/B")
    src, out = root/"original.so", root/"edited.so"
    for tag, args in [(29, ["--set-rpath", "B"]), (1, ["--replace-needed", "libchoice.so", "B"])]:
        for mode, delta in [("static", 0), ("static", 1), ("tls", 0), ("tls", 1),
                            ("mutable", 1), ("ifunc", 1), ("absolute", 0)]:
            data, held = source(raw, tag, delta, mode)
            src.write_bytes(data)
            runnable = mode in ("static", "tls")
            if runnable:
                assert fixture.observe(src) == (31, held)
            if lake and tag == 29 and mode == "static":
                result = subprocess.run([lake, "env", "lean", "--run", "tests/AdditionSource.lean", *args, src],
                                        cwd=fixture.ROOT/"theory")
                assert result.returncode == (0 if delta else 1)
            out.write_bytes(b"previous output")
            edit = subprocess.run([tool, *args, "--output", out, src], capture_output=True)
            if edit.returncode:
                assert edit.returncode == 1 and out.read_bytes() == b"previous output"
                assert not runnable or (tag == 29 and delta == 0)
            else:
                assert runnable and fixture.observe(out) == (79, held)
            print(args[0], mode, delta, "refused" if edit.returncode else "preserved")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tool", type=Path, default=fixture.COMMAND)
    parser.add_argument("--lake", help="also check the original-file SET capacity witness with this Lake executable")
    opts = parser.parse_args()
    with TemporaryDirectory(prefix="elf-relocation-symbol-") as tmp:
        check(Path(tmp), opts.tool.resolve(), opts.lake)
