"""Read the original interpreter's file extent in a running executable of each GNU link type."""
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[5] / "editor" / "tests"))
from comparison import upstream

GUEST = r"""
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int fd = open("/proc/self/exe", O_RDONLY);
    char bytes[4096];
    size_t count = strlen(argv[2]) + 1;
    if (fd == -1 || count > sizeof(bytes) ||
        pread(fd, bytes, count, strtoll(argv[1], NULL, 10)) != (ssize_t)count) return 3;
    printf("%d\n", memcmp(bytes, argv[2], count) == 0);
    return 23;
}
"""


def interp(data):
    assert data[4:6] == bytes([2, 1])
    phoff = struct.unpack_from("<Q", data, 32)[0]
    stride, count = struct.unpack_from("<HH", data, 54)
    for i in range(count):
        tag, _, off, _, _, size, _, _ = struct.unpack_from("<IIQQQQQQ", data, phoff + i * stride)
        if tag == 3:
            return off, data[off:off + size].split(b"\0", 1)[0]
    raise ValueError("No interpreter")


def main():
    if platform.machine() != "aarch64":
        raise SystemExit("This recorded GNU linker layout requires AArch64 Linux.")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        cpp = upstream(work)
        for mode in ["-pie", "-no-pie"]:
            source = work / "original"
            subprocess.run(["cc", "-fPIE", mode, "-fuse-ld=bfd", "-x", "c", "-", "-o", source],
                           input=GUEST, text=True, check=True)
            before = source.read_bytes()
            off, old = interp(before)
            parent, name = old.rsplit(b"/", 1)
            replacement = parent + b"/./././" + name

            def observe(file):
                guest = subprocess.run([file, str(off), old], capture_output=True)
                assert guest.returncode == 23
                return int(guest.stdout)

            assert observe(source) == 1
            for flags in [[], ["--no-clobber-old-sections"]]:
                out = work / "published"
                edit = subprocess.run([cpp, "--debug", *flags, "--set-interpreter", replacement,
                                       "--output", out, source], capture_output=True, check=True)
                after = out.read_bytes()
                new_off, new = interp(after)
                assert new == replacement
                value = observe(out)
                assert value == int(after[off:off + len(old) + 1] == old + b"\0")
                phoff = struct.unpack_from("<Q", after, 32)[0]
                stride, count = struct.unpack_from("<HH", after, 54)
                in_program_table = phoff <= off and off + len(old) + 1 <= phoff + stride * count
                print(mode, bool(flags), off, new_off, value, after.count(old + b"\0"), in_program_table,
                      [line.decode() for line in edit.stderr.splitlines() if b"needed pages" in line])
                if mode == "-no-pie" and flags:
                    assert value == 0


if __name__ == "__main__":
    main()
