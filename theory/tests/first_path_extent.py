"""AArch64 GNU ld/glibc: first RUNPATH preserves an original observed LOAD size byte."""
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from named_dependency import directory
from needed_version import OLD, NEW, provider
from needed_wire import ENV, run


def requesters(root):
    lib = root / "p"
    lib.mkdir()
    for name, value in [(OLD, 31), (NEW, 79)]:
        provider(lib, name, value, "PACKAGE_1")
    exe = root / "original"
    run("cc", "-fuse-ld=bfd", "-no-pie", "-fPIC",
        "-Wl,-z,lazy,-z,norelro,-z,noseparate-code,--spare-dynamic-tags=5",
        "-Wl,-z,max-page-size=65536,-z,common-page-size=65536",
        "-x", "c", "-", "-L" + str(lib), "-lold", "-o", exe, input=b"""
#include <stdio.h>
#include <stdlib.h>
extern int answer(void);
int main(int argc, char **argv) {
    if (argc != 2) return 1;
    const volatile unsigned char *held = (void *)strtoul(argv[1], NULL, 0);
    printf("%d %u\\n", answer(), *held);
    return 0;
}""")
    assert any(b"JUMP_SLOT" in row and b"answer@PACKAGE_1" in row
               for row in run("readelf", "-rW", exe).stdout.splitlines())
    data = bytearray(exe.read_bytes())
    ps, ss, *_ = directory(data)
    rx, = (p for p in ps if p[:2] == (1, 5))
    phoff, = struct.unpack_from("<Q", data, 32)
    phentsize, = struct.unpack_from("<H", data, 54)
    field = phoff + ps.index(rx) * phentsize + 32
    syms, = (s for s in ss if s[1] == 2)
    slot = next(pos for pos in range(syms[4], syms[4]+syms[5], syms[9]) if data[pos+4] == 4)
    # Turn one local STT_FILE into a one-byte absolute STT_OBJECT. The guest
    # independently reads this original virtual address after each edit.
    for byte in (0, 1, 2):
        address = rx[3] + field + byte - rx[2]
        struct.pack_into("<BBHQQ", data, slot+4, 1, 0, 0xfff1, address, 1)
        original = root / f"held-{byte}"
        original.write_bytes(data)
        original.chmod(0o755)
        yield original, address, data[field+byte]


def check(tool, root):
    path = "$ORIGIN/p:" + ":".join(f"$ORIGIN/dir-{i}" for i in range(16))
    for src, address, value in requesters(root):
        def guest(file, answer, env):
            for mode in [{}, {"LD_BIND_NOW": "1"}]:
                p = subprocess.run([file, hex(address)], env=ENV | env | mode, capture_output=True)
                if answer is None:
                    assert p.returncode == 127 and NEW.encode() in p.stderr, p
                else:
                    assert (p.returncode, p.stdout) == (0, f"{answer} {value}\n".encode()), p

        guest(src, 31, {"LD_LIBRARY_PATH": str(root/"p")})
        dest, renamed = root / "path", root / "renamed"
        emitted = []
        for flags in ([], ["--print-rpath"]):
            result = run(tool, *flags, "--set-rpath", path, "--output", dest, src)
            assert result.stdout == (b"\n" if flags else b"")
            assert run(tool, "--print-rpath", dest).stdout == path.encode() + b"\n"
            guest(dest, 31, {})
            emitted.append(dest.read_bytes())
        assert emitted[0] == emitted[1]
        run(tool, "--replace-needed", OLD, NEW, "--output", renamed, dest)
        guest(renamed, 79, {})
        private = root/"p"/NEW
        private.rename(root/NEW)
        guest(renamed, None, {})
        (root/NEW).rename(private)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-first-path-") as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
