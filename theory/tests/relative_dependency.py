"""AArch64 GNU BFD / glibc: path and dependency edits retain the original reads through a relocated pointer."""
import os
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from named_dependency import directory, dynamic, readings
from needed_version import OLD, VERSIONED_BINDING, provider
from needed_wire import ENV, run

LONG = "my-versioned-package-dependency.so.1"
GUEST = VERSIONED_BINDING + """
print(library.call(), getattr(library, 'old.so')(), library.x(), library.watch())
assert slot.value == answer
"""


def requester(root, offset, *, suffix=False, expected="ibold.so", linker=()):
    src = root / f"watch-{offset}.so"
    run("cc", "-nostdlib", "-shared", "-fPIC", "-fuse-ld=bfd",
        "-Wl,--build-id=none,--hash-style=both,--spare-dynamic-tags=5", f"-DAT={offset}", f"-DSUFFIX={int(suffix)}",
        f'-DEXPECTED="{expected}"', *linker,
        "-x", "c", "-", "-L" + str(root), "-lold", "-o", src, input=b"""
        extern int answer(void);
        extern const unsigned char __ehdr_start[] __attribute__((visibility("hidden")));
        static const unsigned char * volatile slot = __ehdr_start + AT;
        #if SUFFIX
        int watch(void) {
            static const unsigned char expected[] = EXPECTED;
            const unsigned char *p = slot;
            for (unsigned i = 0; i < sizeof expected; ++i)
                if (p[i] != expected[i]) return 0;
            return 1;
        }
        #else
        int watch(void) { return *slot; }
        #endif
        int call(void) { return answer(); }
        int alias(void) __asm__("old.so"); int alias(void) { return 46; }
        int x(void) { return 7; }
        """)
    relative, = (r for r in run("readelf", "-rW", src).stdout.splitlines() if b"R_AARCH64_RELATIVE" in r)
    assert int(relative.split()[-1], 16) == offset
    return src


def load_size_field(file):
    raw = file.read_bytes()
    programs = directory(raw)[0]
    i = next(i for i, p in enumerate(programs) if p[0] == 1)
    load = programs[i]
    phoff, = struct.unpack_from("<Q", raw, 32)
    stride, = struct.unpack_from("<H", raw, 54)
    field = phoff + i * stride + 32  # ELF64 p_filesz
    assert load[2] == load[3] == 0 and field + 8 <= load[5]
    return field


def check_file(tool, file, owner, value, byte, *, path=None):
    assert readings(file) == (owner.encode(),) * 3
    assert run(tool, "--print-needed", file).stdout == owner.encode() + b"\n"
    assert b"File: " + owner.encode() + b" " in run("readelf", "-VW", file).stdout
    jump, = (row.split()[0] for row in run("readelf", "-rW", file).stdout.splitlines()
             if b"JUMP_SLOT" in row and b"answer@PACKAGE_1" in row)
    env = ENV if path is not None else ENV | {"LD_LIBRARY_PATH": str(file.parent)}
    providers = file.parent if path is None else file.parent / path.removeprefix("$ORIGIN/")
    if path is not None:
        before = file.read_bytes()
        assert run(tool, "--print-rpath", file).stdout == path.encode() + b"\n"
        assert file.read_bytes() == before
    for mode in (os.RTLD_LAZY, os.RTLD_NOW):
        guest = [sys.executable, "-c", GUEST, file, str(mode), jump]
        result = subprocess.run(guest, capture_output=True, check=True, env=env)
        actual = tuple(map(int, result.stdout.split()))
        assert actual == (value, 46, 7, byte), (file.name, mode, actual, byte)
        private = providers / owner
        away = private.rename(providers / "withdrawn")
        try:
            missing = subprocess.run(guest, capture_output=True, env=env)
            assert missing.returncode and (owner + ": cannot open").encode() in missing.stderr, missing
        finally:
            away.rename(private)


def edit(tool, src, old, printing, *operation):
    dest = src.parent / "replacement.so"
    results = []
    for flags in ([], [printing]):
        dest.write_bytes(b"prior destination")
        result = subprocess.run([tool, *flags, *operation, "--output", dest, src],
                                capture_output=True, env=ENV)
        if result.returncode:
            assert dest.read_bytes() == b"prior destination", result
        assert result.stdout == (old.encode() + b"\n" if flags else b"")
        results.append((result.returncode, dest.read_bytes()))
    assert [code for code, _ in results] == [0, 0], (src.name, operation)
    assert results[0] == results[1]
    return dest


def replace(tool, src, old, new):
    return edit(tool, src, old, "--print-needed", "--replace-needed", old, new)


def dynamic_fields(file):
    raw = file.read_bytes()
    segment, = (p for p in directory(raw)[0] if p[0] == 2)
    return dict(dynamic(raw, segment[2], segment[5]))


def check_paths(tool, root):
    old = "$ORIGIN/old-provider"
    resident = "$ORIGIN/resident-new-provider-location"
    longer = "$ORIGIN/another-long-nonresident-provider-location"
    values = {old: 31, resident: 55, longer: 79}
    for name, value in values.items():
        private = root / name.removeprefix("$ORIGIN/")
        private.mkdir()
        provider(private, OLD, value, "PACKAGE_1")
    linker = ["-L" + str(root / old.removeprefix("$ORIGIN/")),
              "-Wl,--enable-new-dtags,-rpath," + old + ",-soname," + resident]
    for suffix in ("old-provider", "r"):
        def link(offset):
            return requester(root, offset, suffix=True, expected=suffix, linker=linker)
        tags = dynamic_fields(link(0))
        src = link(tags[5] + tags[29] + len(old) - len(suffix))
        check_file(tool, src, OLD, values[old], 1, path=old)
        for pair in [(resident, longer), (longer, resident)]:
            file, path = src, old
            for i, new in enumerate(pair):
                file = edit(tool, file, path, "--print-rpath", "--set-rpath", new).rename(root / f"path-{i}.so")
                check_file(tool, file, OLD, values[new], 1, path=new)
                path = new


def check_edits(tool, src, watched, first, second):
    check_file(tool, src, OLD, 31, watched)
    out = replace(tool, src, OLD, first[0]).rename(src.parent / "first.so")
    check_file(tool, out, *first, watched)
    check_file(tool, replace(tool, out, first[0], second[0]), *second, watched)


def check(tool, root):
    for name, value in ((OLD, 31), (LONG, 79), ("b", 31)):
        provider(root, name, value, "PACKAGE_1")
    field = load_size_field(requester(root, 0))
    for offset in (field + 3, field):
        src = requester(root, offset)
        assert load_size_field(src) == field
        byte = src.read_bytes()[offset]
        check_edits(tool, src, byte, (LONG, 79), ("b", 31))

    # The original pointer starts one byte into the runtime NEEDED spelling.
    tags = dynamic_fields(requester(root, 0, suffix=True))
    src = requester(root, tags[5] + tags[1] + 1, suffix=True)
    for name, value in (("liXold.so", 55), ("Xibold.so", 61)):
        provider(root, name, value, "PACKAGE_1")
        check_edits(tool, src, 1, (name, value), (LONG, 79))
    check_paths(tool, root)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-relative-dependency-") as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
