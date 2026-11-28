"""Compare a section's displayed name, its stored string, and the running loader."""
import argparse
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile


def directories(data):
    assert data[:6] == b"\x7fELF\x02\x01", "requires a little-endian ELF64 host"
    ph, sh = struct.unpack_from("<QQ", data, 32)
    pe, pn, se, sn, ni = struct.unpack_from("<5H", data, 54)
    progs = [(p, struct.unpack_from("<II6Q", data, p)) for p in range(ph, ph+pe*pn, pe)]
    secs = [(p, struct.unpack_from("<IIQQQQIIQQ", data, p)) for p in range(sh, sh+se*sn, se)]
    names = secs[ni][1][4]
    return (next(pair for pair in progs if pair[1][0] == 3),
            {bytes(data[names+s[0]:]).split(b"\0", 1)[0]: (p, s) for p, s in secs})


GUEST = """
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <sys/auxv.h>
#include <unistd.h>
__attribute__((used,section(".second"))) static const char spelling[] = OLD;
int main(int argc, char **argv) {
    if (argc != 2 || unlink(argv[1])) return 10;
    void *h = dlopen(argv[1], RTLD_NOLOAD | RTLD_NOW);
    struct link_map *map;
    if (!h || dlinfo(h, RTLD_DI_LINKMAP, &map)) return 11;
    return map->l_addr != getauxval(AT_BASE);
}
"""


def check(binary, temp, counted_only, source_lean=None):
    env = os.environ | {"LC_ALL": "C"}
    host = Path("/usr/bin/true").read_bytes()
    _, seg = directories(host)[0]
    loader = Path(os.fsdecode(host[seg[2]:seg[2]+seg[5]-1])).resolve(strict=True)
    old, new = temp/"long-interpreter", temp/"ld"
    src, out, corrected, shared = [temp/k for k in ("source", "out", "corrected", "shared")]
    subprocess.run(["/usr/bin/cc", "-x", "c", "-Os", "-s", "-Wl,--build-id=none",
                    "-Wl,--dynamic-linker="+str(old), "-DOLD="+json.dumps(str(old)),
                    "-o", src, "-", "-ldl"], input=GUEST.encode(), check=True, env=env)
    data = bytearray(src.read_bytes())
    (p, _), sec = directories(data)
    second, loc = sec[b".second"]
    named, label = sec[b".interp"]
    assert loc[4] != label[4] and data[loc[4]:loc[4]+loc[5]] == os.fsencode(old)+b"\0"
    # The linker allocated this storage in a LOAD. PT_INTERP now owns its bytes.
    struct.pack_into("<5Q", data, p+8, loc[4], loc[3], loc[3], loc[5], loc[5])
    struct.pack_into("<Q", data, second+32, 0)
    src.write_bytes(data)

    def observe(file, path):
        path.symlink_to(loader)
        subprocess.run([file, path], check=True, env=env)
        assert not path.exists()
        try:
            subprocess.run([file, path], check=True, env=env)
        except FileNotFoundError:
            pass
        else:
            raise AssertionError("kernel opened a withdrawn interpreter")
        printed = subprocess.check_output([binary, "--print-interpreter", file], env=env).rstrip(b"\n")
        dump = subprocess.check_output(["/usr/bin/readelf", "-p", ".interp", file], env=env)
        stored, = re.findall(rb"^\s*\[\s*0\]\s+([^\n]*)", dump, re.M)
        assert printed == os.fsencode(path)
        return stored

    assert observe(src, old) == os.fsencode(old)
    if source_lean:
        probe = Path(__file__).resolve().with_name("PathOccurrenceCheck.lean")

        def run(source, name, destination, admitted):
            answer = subprocess.check_output([source_lean, "--run", probe, source, name, destination])
            assert answer.strip() == admitted, answer
            destination.chmod(0o755)
            assert observe(destination, name) == os.fsencode(name)

        run(src, new, out, b"[true, true]")
        run(out, old, corrected, b"[false, true]")
        # Retain each original offset word as an independent raw file section.
        pinned = bytearray(data)
        for shdr, offset in ((sec[b".comment"][0], named+24), (second, p+8)):
            struct.pack_into("<Q", pinned, shdr+8, 0)
            struct.pack_into("<3Q", pinned, shdr+16, 0, offset, 8)
        src.write_bytes(pinned)
        run(src, new, shared, b"[true, false]")
        # Retain the former named 'n' as a separate original program payload.
        phoff = struct.unpack_from("<Q", data, 32)[0]
        stride, count = struct.unpack_from("<HH", data, 54)
        row = next(i for i in range(phoff, phoff+stride*count, stride)
                   if struct.unpack_from("<I", data, i)[0] == 0x6474e550)
        i = len(os.fsencode(new))
        assert data[label[4]+i] == ord("n")
        struct.pack_into("<II6Q", data, row, 0x6f123456, 4, label[4]+i, label[3]+i, label[3]+i, 1, 1, 1)
        src.write_bytes(data)
        run(src, new, shared, b"[false, true]")
        assert shared.read_bytes()[label[4]+i] == ord("n")
        print("source branch restored the longer name and selected opposite layouts for the two grants")
        return
    subprocess.run([binary, "--set-interpreter", new, "--output", out, src], check=True, env=env)
    out.chmod(0o755)
    actual = observe(out, new)
    b = bytearray(out.read_bytes())
    (_, interp), sections = directories(b)
    sh, s = sections[b".interp"]
    assert sh == named and s[5] == len(os.fsencode(new))+1
    last = s[4]+s[5]-1
    assert b[last] == (ord("n") if counted_only else 0)
    assert actual == os.fsencode(new)+(b"n" if counted_only else b"")
    print("trial named final byte", b[last], "section suffix", actual[len(os.fsencode(new)):])
    fixed = b.copy()
    fixed[last] = 0
    corrected.write_bytes(fixed)
    corrected.chmod(0o755)
    assert observe(corrected, new) == os.fsencode(new)
    # A different equation solution keeps the original last byte at its address.
    assert b[interp[2]:interp[2]+s[5]] == os.fsencode(new)+b"\0"
    original_end = label[4]+s[5]-1
    assert data[original_end] == ord("n") and original_end == last
    b[original_end] = data[original_end]
    struct.pack_into("<QQ", b, sh+16, interp[3], interp[2])
    shared.write_bytes(b)
    shared.chmod(0o755)
    assert observe(shared, new) == os.fsencode(new)
    print("one-byte correction and shared named/nominal spelling each passed the three consumers")

    # Ask the same ordinary editor to grow the count back on its own result.
    # Linux has reserved the old length, but the now-short named row limits this search.
    restored = temp/"regrown"
    sentinel = b"previous published file"
    restored.write_bytes(sentinel)
    refused = subprocess.run([binary, "--set-interpreter", old, "--output", restored, out],
                             env=env, capture_output=True)
    assert refused.returncode and restored.read_bytes() == sentinel
    original_wire = os.fsencode(old)+b"\0"
    for file in (out, shared):
        b = bytearray(file.read_bytes())
        (_, phdr), sections = directories(b)
        sh, current = sections[b".interp"]
        assert current[5] < len(original_wire) == phdr[5] and phdr[3] == loc[3]
        former_named = bytes(b[label[4]:label[4]+label[5]])
        # Restore the request at its existing nominal and mapped backing; the named
        # section can independently select that same backing at the longer bound.
        b[phdr[2]:phdr[2]+phdr[5]] = original_wire
        struct.pack_into("<3Q", b, sh+16, phdr[3], phdr[2], len(original_wire))
        restored.write_bytes(b)
        restored.chmod(0o755)
        assert b[label[4]:label[4]+label[5]] == former_named
        assert observe(restored, old) == os.fsencode(old)
    print("ordinary regrowth refused, original-width section rebinding ran and kept the original mapped name bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--counted-only", action="store_true",
                        help="verify the historical trial whose section ends in 'n'")
    parser.add_argument("--source-lean", type=Path, help="exercise the patched source in its Lean environment")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="i", dir="/tmp") as t:
        check(args.binary.resolve(), Path(t), args.counted_only, args.source_lean)
