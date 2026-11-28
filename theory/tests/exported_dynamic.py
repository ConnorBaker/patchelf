"""Check GNU AArch64 ELF64LE DYNAMIC edits against a live, sized data export."""
import argparse
import platform
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

from named_dependency import ENV, directory, dynamic, run, string

ROOT = Path(__file__).resolve().parents[2]
GUEST = """import ctypes as c, sys
d = c.CDLL(sys.argv[1])
print(c.c_ubyte.in_dll(d, 'buf').value, flush=True)
assert d.main(0, None) == 0
"""


def guest(file, value):
    assert run(sys.executable, "-c", GUEST, file).stdout == f"{value}\nHello World\n".encode()


def check(tool, work):
    src, out = work/"source.so", work/"edited.so"
    run("cc", "-fPIC", "-O2", "-g", "-fuse-ld=bfd", "-shared", "-Wl,-z,noexecstack",
        ROOT/"tests/simple.c", "-o", src)
    raw = src.read_bytes()
    _, sections, _, _, _ = directory(raw)
    owner, table = next((i, s) for i, s in enumerate(sections) if s[1] == 6)
    tags = [k for k, _ in dynamic(raw, table[4], table[5])]
    names = run(tool, "--print-needed", src).stdout
    assert names == b"libc.so.6\n" and 21 not in tags
    symbols = {}
    for sym in (s for s in sections if s[1] in (2, 11)):
        pool = sections[sym[6]][4]
        row, = (p for p in range(sym[4], sym[4]+sym[5], sym[9])
                if string(raw, pool+struct.unpack_from("<I", raw, p)[0]) == b"buf")
        symbols[sym[1]] = row
    assert symbols.keys() == {2, 11}
    for tag, argv in [(1, ["--add-debug-tag"]), (12, ["--add-needed", "libc.so.6"])]:
        offset = 16*tags.index(tag)
        refusals = 0
        for bind, vis, runtime_only, shift in [(1,0,False,0), (2,0,False,0), (1,3,False,0),
                                               (1,0,True,0), (1,0,True,1)]:
            data = bytearray(raw)
            for kind, row in symbols.items():
                if kind == 11 or not runtime_only:
                    struct.pack_into("<BBHQQ", data, row+4, 16*bind, vis, owner, table[3]+offset+shift, 1)
            src.write_bytes(data)
            original = data[table[4]+offset+shift]
            guest(src, original)
            results = []
            for flags, stdout in [([], b""), (["--print-needed"], names)]:
                out.write_bytes(b"unpublished")
                edit = subprocess.run([tool, *flags, *argv, "--output", out, src], env=ENV, capture_output=True)
                assert src.read_bytes() == data and edit.stdout == stdout, (argv, edit)
                results.append((edit.returncode, out.read_bytes()))
            assert results[0] == results[1], (argv, bind, vis, runtime_only, shift)
            status, fresh = results[0]
            if status:
                assert status == 1 and shift == 0 and fresh == b"unpublished", (argv, edit)
                refusals += 1
                continue
            guest(out, original)
            ph, = (p for p in directory(fresh)[0] if p[0] == 2)
            after = [k for k, _ in dynamic(fresh, ph[2], ph[5])]
            assert after.count(21) == int(tag == 1) and after.count(1) == tags.count(1)+int(tag == 12)
            assert run(tool, "--print-needed", out).stdout == names * (1+int(tag == 12))
        print(*argv, f"{refusals} refused, {5-refusals} published and executed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", type=Path)
    args = parser.parse_args()
    if (sys.platform, platform.machine(), sys.byteorder, platform.libc_ver()[0]) != ("linux", "aarch64", "little", "glibc"):
        raise SystemExit("requires AArch64 Linux/glibc and GNU ld.bfd")
    with TemporaryDirectory(prefix="elf-export-") as tmp:
        check(args.command.resolve(), Path(tmp))
