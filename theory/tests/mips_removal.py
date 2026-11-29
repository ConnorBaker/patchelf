"""Run with EDITOR MIPSEL_TESTS_MAIN QEMU_MIPSEL GNU_SYSROOT LIBFOO_DIRECTORY.

Use the GNU MIPS O32 build of the upstream tests/main executable and its libfoo.so
and libbar.so. In addition to the debugger cell, the guest reads an original
DYNAMIC operand byte and declares it as a one-byte ELF object.
"""
from itertools import takewhile
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from needed_wire import ENV


def observer(original, byte):
    data = bytearray(original)
    assert data[:6] == b"\x7fELF\x01\x01" and struct.unpack_from("<H", data, 18) == (8,)
    shoff, = struct.unpack_from("<I", data, 32)
    stride, count = struct.unpack_from("<HH", data, 46)
    sections = [struct.unpack_from("<10I", data, shoff + i * stride) for i in range(count)]
    dyn, = (i for i, sec in enumerate(sections) if sec[1] == 6)  # SHT_DYNAMIC
    va, start, length = sections[dyn][3:6]
    rows = struct.iter_unpack("<II", data[start:start + length])
    slot, = (i for i, (tag, _) in enumerate(takewhile(lambda r: r[0] != 0, rows))
             if tag == 0x70000035)  # DT_MIPS_RLD_MAP_REL
    addr = va + 8 * slot + 4 + byte
    expected = data[start + 8 * slot + 4 + byte]
    table, = (s for s in sections if s[1] == 2)  # SHT_SYMTAB
    names = sections[table[6]][4]
    entries = {}
    for pos in range(table[4], table[4] + table[5], table[9]):
        name, value, size, info, _, section = struct.unpack_from("<IIIBBH", data, pos)
        label = data[names + name:data.index(0, names + name)]
        if info & 15 == 2 and label == b"main":
            text = sections[section]
            entries["code"] = text[4] + value - text[3]
            assert size >= 20
        if info == 4 and label.rsplit(b"/", 1)[-1] == b"main.c":
            entries["symbol"] = pos
    # lui/ori $t0,ptr; lbu $v0,0($t0); jr $ra; nop
    struct.pack_into("<5I", data, entries["code"], 0x3c080000 | (addr >> 16),
                     0x35080000 | (addr & 0xffff), 0x91020000, 0x03e00008, 0)
    struct.pack_into("<IIBBH", data, entries["symbol"] + 4, addr, 1, 1, 0, dyn)
    return data, expected


def check(tool, main, emulator, sysroot, libraries, root):
    def run(*args):
        return subprocess.run(args, env=ENV, capture_output=True, timeout=30)

    def guest(file, value):
        file.chmod(0o755)
        result = run(emulator, "-L", sysroot, "-E", f"LD_LIBRARY_PATH={libraries}",
                     "-E", "LD_PRELOAD=libfoo.so", file)
        assert result.returncode == value and not result.stderr, result

    src, dst = root / "main", root / "edited"
    for byte in [0, 3]:
        data, value = observer(main.read_bytes(), byte)
        assert (value != 0) == (byte == 0)
        src.write_bytes(data)
        guest(src, value)
        for action, query, before, after in [
            (["--remove-rpath"], "--print-rpath", b"/nonexistent\n", b"\n"),
            (["--remove-needed", "libfoo.so"], "--print-needed", b"libfoo.so\nlibc.so.6\n", b"libc.so.6\n"),
        ]:
            outputs = []
            for prints in ([], [query]):
                dst.write_bytes(b"prior destination")
                result = run(tool, *prints, *action, "--output", dst, src)
                assert result.stdout == (before if prints else b""), result
                assert result.returncode == (1 if byte == 0 else 0), result
                if byte == 0:
                    assert b"changed initialized DYNAMIC object" in result.stderr, result
                else:
                    assert not result.stderr, result
                outputs.append(dst.read_bytes())
            assert outputs[0] == outputs[1]
            if byte == 0:
                assert outputs[0] == b"prior destination"
            else:
                result = run(tool, query, dst)
                assert result.returncode == 0 and result.stdout == after, result
                guest(dst, value)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        check(*(Path(x).resolve() for x in sys.argv[1:]), Path(tmp))
