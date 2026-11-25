"""Native Linux PT_INTERP, pathname resolution, and an independent file-byte subscriber."""
import errno
import os
from pathlib import Path
import re
import struct
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parents[1]
GUEST = r"""
#define _GNU_SOURCE
#include <elf.h>
#include <fcntl.h>
#include <link.h>
#include <stdio.h>
#include <sys/auxv.h>
#include <unistd.h>
int main(void) {
    const ElfW(Phdr) *p = (const void *)getauxval(AT_PHDR);
    for (size_t i = 0; i < getauxval(AT_PHNUM); ++i)
        if (p[i].p_type == PT_INTERP) {
            unsigned char byte;
            int fd = open("/proc/self/exe", O_RDONLY);
            if (pread(fd, &byte, 1, p[i].p_offset + p[i].p_filesz - 2) != 1) return 2;
            printf("%u\n", byte);
            return 0;
        }
    return 1;
}
"""

def run(*cmd, **kw):
    return sp.run(cmd, check=True, capture_output=True, **kw).stdout

def interp(file):
    endian = "<" if file[5] == 1 else ">"
    def get(fmt, pos):
        return struct.unpack_from(endian + fmt, file, pos)[0]
    if file[4] == 2:
        base, count, stride = get("Q", 32), get("H", 56), get("H", 54)
        word, off, length = "Q", 8, 32
    else:
        base, count, stride = get("I", 28), get("H", 44), get("H", 42)
        word, off, length = "I", 4, 16
    for row in range(base, base + count * stride, stride):
        if get("I", row) == 3:
            return get(word, row + off), get(word, row + length)
    raise AssertionError("no PT_INTERP")

def write_exe(path, data):
    path.write_bytes(data)
    path.chmod(0o755)

def fails(path, number):
    try:
        run(path)
    except OSError as e:
        assert e.errno == number, e
    else:
        raise AssertionError(f"{path} unexpectedly ran")

with tempfile.TemporaryDirectory(prefix="elf-interp-") as tmp:
    d = Path(tmp)
    sh = run("readelf", "-lW", "/bin/sh", text=True, env={**os.environ, "LC_ALL":"C"})
    loader = re.search(r"Requesting program interpreter: ([^\]]+)", sh)[1]
    old, new = d / "old-loader", d / "new-loader"
    old.symlink_to(loader)
    new.symlink_to(loader)
    original, edited = d / "original", d / "edited"
    run("cc", "-x", "c", "-", "-o", original, "-Wl,--dynamic-linker=" + str(d / ("L"*80)), input=GUEST.encode())
    data = bytearray(original.read_bytes())
    pos, size = interp(data)
    originalPath = os.fsencode(old)
    data[pos:pos+size] = (originalPath+b"\0").ljust(size-1,b"Q") + b"\0"
    write_exe(original,data)
    marker = pos+size-2
    assert run(original) == b"81\n"
    def edit(addr, check=True):
        return sp.run(["lake", "env", "lean", "--run", "tests/Interpreter.lean", original, edited,
                       old, new, str(addr)], cwd=HERE, check=check, capture_output=True)
    assert edit(pos + next(i for i,(a,b) in enumerate(zip(originalPath,os.fsencode(new))) if a!=b),
                check=False).returncode != 0
    assert not edited.exists()
    edit(marker)
    edited.chmod(0o755)
    result = edited.read_bytes()
    expected = bytearray(data)
    expected[pos:pos+len(os.fsencode(new))+1] = os.fsencode(new) + b"\0"
    assert result == expected and run(edited) == b"81\n"
    new.unlink()
    assert run(original) == b"81\n"
    fails(edited, errno.ENOENT)
    new.symlink_to(loader)
    old.unlink()
    fails(original, errno.ENOENT)
    assert run(edited) == b"81\n"
    control = d / "control"
    expected[pos+len(os.fsencode(new))+1:pos+size] = bytes(size-len(os.fsencode(new))-1)
    write_exe(control,expected)
    assert run(control) == b"0\n"
    expected[pos+size-1] = ord("X")
    write_exe(control,expected)
    fails(control, errno.ENOEXEC)
    print("Original and edited subscribers read 81; zero padding gives 0. Withdrawing each loader distinguishes the paths. A nonzero final byte fails ENOEXEC.")
