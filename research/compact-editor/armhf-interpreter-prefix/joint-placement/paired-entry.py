"""Run the selected-entry pair trial, singleton controls and public phase failures."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import runpy
import shutil
import struct
import subprocess

original = runpy.run_path(str(Path(__file__).with_name("interpreter-after-pool.py")))
fixtures = original["FIXTURES"]
interpreter, path, libc = (original[key] for key in ("INTERP", "RUNPATH", "OLD"))
prints = ["--print-interpreter", "--print-rpath", "--print-needed"]
page = ["--page-size", "4096"]
set_i, set_p = ["--set-interpreter", interpreter], ["--set-rpath", path]


def invoke(tool, argv, src, dest, status, stdout):
    dest.write_bytes(b"SENTINEL")
    before = src.read_bytes()
    result = subprocess.run([tool, *argv, "--output", dest, src], capture_output=True)
    assert result.returncode == status and result.stdout == stdout, (argv, result)
    assert src.read_bytes() == before
    if status:
        assert dest.read_bytes() == b"SENTINEL" and result.stderr
    return dest.read_bytes()


def check(args, tmp):
    stock = fixtures / "no-rpath-mipsel"
    out = tmp / "out"
    old = b"/lib/ld.so.1\n"
    lines = old + b"\n" + libc + b"\n"
    needed = tmp / "interp-arg"
    needed.write_bytes(interpreter)
    for arch in ("mips", "mipsel"):
        src = fixtures / ("no-rpath-" + arch)
        expected = invoke(args.trial, [*set_p, *set_i], src, out, 0, b"")
        assert invoke(args.trial, [*page, *prints, "--interpreter", "@" + str(needed), *set_p],
                      src, out, 0, lines) == expected
        original["final_reads"](args.upstream, out, libc)
        following = tmp / "renamed"
        invoke(args.upstream, ["--replace-needed", libc, original["NEW"]], out, following, 0, b"")
        original["final_reads"](args.upstream, following, original["NEW"])
        for tool in (args.broader, args.upstream):
            invoke(tool, [*page, *prints, *set_i, *set_p], src, out, 0, lines)
            original["final_reads"](args.upstream, out, libc)
        selected_path = invoke(args.selected, set_p, src, out, 0, b"")
        assert invoke(args.trial, set_p, src, out, 0, b"") == selected_path
    standalone = invoke(args.broader, [*page, *set_i], stock, out, 0, b"")
    if args.narrow:
        invoke(args.trial, [*page, *set_i], stock, out, 1, b"")
    else:
        assert invoke(args.trial, [*page, *set_i], stock, out, 0, b"") == standalone
    for noted in original["note_sources"](tmp):
        held = original["note_bytes"](noted)
        for tool in (args.trial, args.upstream):
            invoke(tool, [*page, *prints, *set_i, *set_p], noted, out, 0, lines)
            assert original["note_bytes"](out) == held
        first = tmp / "noted-first"
        singleton = invoke(args.selected, set_p, noted, first, 0, b"")
        assert invoke(args.trial, set_p, noted, out, 0, b"") == singleton
        assert original["note_bytes"](first) == held
        # An existing RUNPATH disables the fused constructor; check the actual fallbacks.
        invoke(args.trial, [*prints, *set_i, *set_p], first, out, 1, old)
        invoke(args.upstream, [*prints, *set_i, *set_p], first, out, 0, old + path + b"\n" + libc + b"\n")
        assert original["note_bytes"](out) == held
        if not args.narrow:
            assert invoke(args.trial, [*prints, "--set-interpreter", old.rstrip()], noted, out, 0, lines) == noted.read_bytes()
    # The first file can publish before a later input fails to open.
    copied = tmp / "first"
    shutil.copy2(stock, copied)
    result = subprocess.run([args.trial, *page, *prints, *set_i, *set_p, copied, tmp / "absent"], capture_output=True)
    assert result.returncode == 1 and result.stdout == lines
    original["final_reads"](args.upstream, copied, libc)
    for tool in (args.trial, args.broader, args.upstream):
        invoke(tool, ["--print-interpreter", "--set-interpreter", "@" + str(tmp / "absent")], stock, out, 1, b"")
        invoke(tool, ["--page-size", "0", *prints, *set_i], stock, out, 1, b"")
    invoke(args.trial, ["--page-size", "65536", *prints, *set_i, *set_p], stock, out, 1, b"")
    explicit = invoke(args.upstream, ["--page-size", "65536", *prints, *set_i, *set_p], stock, out, 0, lines)
    assert explicit != invoke(args.upstream, [*page, *prints, *set_i, *set_p], stock, out, 0, lines)
    x86 = fixtures / "no-rpath-amd64"
    prefix = b"/lib64/ld-linux-x86-64.so.2\n"
    invoke(args.trial, [*page, *prints, *set_i, *set_p], x86, out, 1, prefix if args.narrow else prefix + b"\n")

    # A static symbol needs the old program-directory root and complete original size word.
    blocked = tmp / "header-object"
    original["declared_object"](stock, blocked, 28, 76)
    for tool in (args.trial, args.broader):
        invoke(tool, [*page, *prints, *set_i, *set_p], blocked, out, 1, old)
    changed = invoke(args.upstream, [*page, *prints, *set_i, *set_p], blocked, out, 0, lines)
    assert changed[28:104] != blocked.read_bytes()[28:104]
    # Its named interpreter is still /lib/ld.so.1, but the kernel now opens a suffix.
    broken = tmp / "split-interp"
    data = bytearray(stock.read_bytes())
    phoff = struct.unpack_from("<I", data, 28)[0]
    stride, count = struct.unpack_from("<HH", data, 42)
    row, = [i for i in range(phoff, phoff + stride * count, stride) if struct.unpack_from("<I", data, i)[0] == 3]
    pos, size = (struct.unpack_from("<I", data, row + k)[0] for k in (4, 16))
    struct.pack_into("<I", data, row + 4, pos + 1)
    struct.pack_into("<I", data, row + 16, size - 1)
    broken.write_bytes(data)
    same = ["--print-interpreter", "--set-interpreter", old.rstrip()]
    for tool in (args.trial, args.broader):
        invoke(tool, same, broken, out, 1, old)
    assert invoke(args.upstream, same, broken, out, 0, old) == data
    broken = tmp / "bad-phoff"
    data = bytearray(stock.read_bytes())
    struct.pack_into("<I", data, 28, len(data)-8)
    broken.write_bytes(data)
    for tool in (args.trial, args.upstream):
        invoke(tool, prints[:2], broken, out, 1, b"")
    invoke(args.broader, prints[:2], broken, out, 0, old + b"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("trial", "selected", "broader", "upstream"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--narrow", action="store_true")
    with TemporaryDirectory(prefix="elf-paired-entry-") as tmp:
        check(parser.parse_args(), Path(tmp))
