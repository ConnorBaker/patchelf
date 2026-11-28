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


def declared_extent(root, raw, tool, lake):
    data, _ = fixture.original(raw, 0)
    ss = fixture.READERS["rows"](data)[1]
    sections = fixture.sections(data, ss)
    table = sections[b".dynsym"][2]
    rows = fixture.symbol_rows(data, ss, b"witness")
    sym, = (p for p in rows if table[4] <= p < table[4] + table[5])
    address = struct.unpack_from("<Q", data, sym + 8)[0] - 1
    for p in rows:
        struct.pack_into("<QQ", data, p + 8, address, 1)
    one, two, stride = (root / name for name in ("one.so", "two.so", "stride.so"))
    one.write_bytes(data)
    data[sym + 16] = 2  # Only the dynamic symbol's size changes.
    two.write_bytes(data)
    data[sym + 16] = 1
    struct.pack_into("<Q", data, sections[b".rela.dyn"][1] + 56, 16)
    stride.write_bytes(data)
    for file in (one, two, stride):
        assert fixture.observe(file) == (31, 0)
        neighbor = fixture.stored_byte(file, address + 1)
        out = root / "edited.so"
        out.write_bytes(b"previous output")
        edit = subprocess.run([tool, "--set-rpath", "B", "--output", out, file], capture_output=True)
        if file == two:
            assert edit.returncode == 1 and out.read_bytes() == b"previous output"
        else:
            assert edit.returncode == 0 and fixture.observe(out) == (79, 0)
            assert fixture.stored_byte(out, address + 1) != neighbor
    # The refused size-two original also has a feasible representation preserving both bytes.
    alternative = root / "permuted.so"
    swapped, index_va = fixture.swap_names(two.read_bytes())
    alternative.write_bytes(swapped)
    assert fixture.observe(alternative) == (79, 0)
    assert fixture.stored_byte(two, address + 1) == fixture.stored_byte(alternative, address + 1)
    assert fixture.stored_byte(two, index_va) != fixture.stored_byte(alternative, index_va)
    stock = sorted((fixture.ROOT / "tests/no-rpath-prebuild").glob("no-rpath-*"))
    assert len(stock) == 16
    subprocess.run([lake, "env", "lean", "--run", Path(__file__).with_name("StartupRoles.lean").resolve(),
                    one, two, stride, *stock], check=True, cwd=fixture.ROOT / "theory")


def check(root, tool, lake):
    raw = fixture.package(root)
    if lake:
        declared_extent(root, raw, tool, lake)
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
    parser.add_argument("--lake", help="also compare startup readers and check the original-file SET capacity witness")
    opts = parser.parse_args()
    with TemporaryDirectory(prefix="elf-relocation-symbol-") as tmp:
        check(Path(tmp), opts.tool.resolve(), opts.lake)
