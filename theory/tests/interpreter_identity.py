"""Linux/glibc ELF64-LE: a configured interpreter can have three different names."""
import os
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from named_dependency import directory, string
from needed_wire import ENV, run

GUEST = b"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <sys/auxv.h>
#include <unistd.h>
int main(int argc, char **argv) {
    if (unlink(argv[1])) return 1;
    for (char c = 6; c <= 7; ++c) {
        char name[] = {c, 0};
        void *h = dlopen(name, RTLD_NOLOAD | RTLD_NOW);
        struct link_map *m;
        int loader = h && !dlinfo(h, RTLD_DI_LINKMAP, &m) && m->l_addr == getauxval(AT_BASE);
        if (loader != (c == *argv[2])) return 2;
    }
    return 0;
}
"""


def check(tool, root):
    src, dest, alias = (root / s for s in ("guest", "out", "private-ld"))
    run("cc", "-Wl,-z,noexecstack", "-x", "c", "-", "-o", src, "-ldl", input=GUEST)
    data = bytearray(src.read_bytes())
    ph, sh, _, _, labels = directory(data)
    interp, = (s for s in sh if string(data, labels + s[0]) == b".interp")
    configured = bytes(string(data, interp[4]))
    phoff, = struct.unpack_from("<Q", data, 32)
    stride, = struct.unpack_from("<H", data, 54)
    p, = (phoff + i*stride for i, row in enumerate(ph) if row[0] == 3)
    flags, = (phoff + i*stride + 4 for i, row in enumerate(ph) if row[0] == 0x6474e551)
    load, = (r for r in ph if r[0] == 1 and r[2] <= flags and flags + 2 <= r[2] + r[5])
    assert data[flags:flags+2] == b"\x06\0"
    # Linux reads the private path from EOF; glibc registers the mapped flags byte.
    wire = os.fsencode(alias) + b"\0"
    struct.pack_into("<QQ", data, p+8, len(data), load[3] + flags - load[2])
    struct.pack_into("<QQ", data, p+32, len(wire), len(wire))
    data.extend(wire)
    src.write_bytes(data)

    def launch(file, flag):
        alias.symlink_to(os.fsdecode(configured))
        file.chmod(0o755)
        run(file, alias, bytes([flag]))
        try:
            run(file, alias, bytes([flag]))
        except FileNotFoundError:
            return
        raise AssertionError("kernel launched despite absent private interpreter")

    launch(src, 6)
    for printed in ([], ["--print-interpreter"]):
        r = run(tool, *printed, "--set-interpreter", configured, "--output", dest, src)
        assert r.stdout == (configured+b"\n" if printed else b"") and dest.read_bytes() == data
        launch(dest, 6)
    run(tool, "--set-execstack", dest)
    launch(dest, 7)
    src.write_bytes(data[:-1] + b"!")
    dest.write_bytes(b"previous")
    bad = subprocess.run([tool, "--print-interpreter", "--set-interpreter", configured, "--output", dest, src],
                         capture_output=True, env=ENV)
    assert bad.returncode == 1 and bad.stdout == configured+b"\n" and dest.read_bytes() == b"previous"


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
