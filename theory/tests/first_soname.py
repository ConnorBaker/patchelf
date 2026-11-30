"""First SONAME on an AArch64 Linux DSO built by GNU ld.bfd, exercised with glibc."""
import os
import struct
import subprocess
import sys
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from conda_zstd import paths
from named_dependency import directory, dynamic, filename, fixtures, names_for_tag, readings, static_case, string
from needed_wire import ENV, run, tags


# Pass the requested binding mode directly to glibc before calling through the requester.
SPLIT_GUEST = """
import ctypes as c, os, sys
ld = c.CDLL(None)
ld.dlopen.argtypes = [c.c_char_p, c.c_int]
ld.dlopen.restype = c.c_void_p
ld.dlerror.restype = c.c_char_p
file, mode, alias, *watch = sys.argv[1:]
handle = ld.dlopen(os.fsencode(file), int(mode))
if not handle:
    raise OSError(ld.dlerror().decode())
if alias:
    assert ld.dlopen(os.fsencode(alias), int(mode) | os.RTLD_NOLOAD) == handle
library = c.CDLL(None, handle=handle)
if watch:
    link_map = c.c_void_p()
    assert ld.dlinfo(c.c_void_p(handle), 2, c.byref(link_map)) == 0
    base = c.c_size_t.from_address(link_map.value).value
    print(getattr(library, "old.so")(), library.x(), c.c_ubyte.from_address(base + int(watch[0])).value)
print(library.call())
"""


def held_split_replacement(tool, root, launch, path):
    source = root / "held.so"
    ordinal = static_case(root / ("rpath-" + path), source, b"x")
    data = bytearray(source.read_bytes())
    sections = directory(data)[1]
    table, = (s for s in sections if s[1] == 6)
    pool = sections[table[6]]
    needed, = (v for t, v in dynamic(data, table[4], table[5]) if t == 1)
    # A section-defined local object reads the 'i' in the original mapped libold.so.
    address = pool[3] + needed + 1
    sym, = (s for s in sections if s[1] == 2)
    rows = range(sym[4], sym[4] + sym[5], sym[9])
    obj = next(row for i, row in enumerate(rows) if i != ordinal and data[row + 4] & 15 == 4)
    named = sections[sym[6]]
    symbols = data[named[4]:named[4] + named[5]]
    file_name, = struct.unpack_from("<I", data, sym[4] + ordinal * sym[9])
    assert string(data, pool[4] + file_name) == b"x"  # The same index supplies the mapped replacement.
    struct.pack_into("<IBBHQQ", data, obj, symbols.index(b"answer\0"), 1, 0, table[6], address, 1)
    source.write_bytes(data)
    (launch / path / "x").symlink_to(root / "box")
    for old, new, answer in ((None, "libold.so", 31), ("libold.so", "x", 79), ("x", "libold.so", 31)):
        if old:
            out, quiet = root / ("replaced-" + new), root / "quiet-output"
            args = ("--replace-needed", old, new, "--output")
            assert run(tool, *args, quiet, source).stdout == b""
            assert run(tool, "--print-needed", *args, out, source).stdout == b"qibold.so\n"
            assert quiet.read_bytes() == out.read_bytes()
            source = out
        assert readings(source) == (b"qibold.so", new.encode(), new.encode())
        assert filename(source, ordinal) == b"x" and names_for_tag(source, 29) == ([path.encode()],) * 3
        for mode in (os.RTLD_LAZY, os.RTLD_NOW):
            guest = run(sys.executable, "-c", SPLIT_GUEST, source, str(mode), "", str(address), cwd=launch)
            assert guest.stdout == f"46 7 105\n{answer}\n".encode()


def split_first_names(tool, root, broader=None):
    _, src = fixtures(root, runpath=None)
    data = bytearray(src.read_bytes())
    _, sections, _, _, labels = directory(data)
    named, = (s for s in sections if string(data, labels + s[0]) == b".dynstr")
    # The shared NEEDED index keeps the same resident "old.so" suffix in all three views.
    data[data.index(b"libold.so\0", named[4], named[4] + named[5])] = ord("q")
    src.write_bytes(data)
    needed = (b"qibold.so", b"libold.so", b"libold.so")
    assert readings(src) == needed
    assert all(names_for_tag(src, tag) == ([], [], []) for tag in (14, 15, 29))
    if broader:
        for alias in ("red", "ed"):
            file, client = root / alias, root / "mixed-client"
            run(broader, "--set-soname", alias, "--output", file, src)
            run("cc", "-fuse-ld=bfd", "-Wl,--allow-shlib-undefined", "-x", "c", "-", "-x", "none", file,
                "-o", client, input=b"extern int call(void); int main(void) { return call() != 31; }")
            assert alias.encode() in tags(client)[0]
            for following in (False, True):
                if following:
                    run(tool, "--set-rpath", "$ORIGIN", file)
                    assert names_for_tag(file, 29) == ([b"$ORIGIN"],) * 3
                assert readings(file) == needed and names_for_tag(file, 14) == ([alias.encode()],) * 3
                subprocess.run([client], env=ENV | {"LD_LIBRARY_PATH": str(root)}, check=True)
    fresh = "absent-independent-name.so"
    assert fresh.encode() + b"\0" not in src.read_bytes()
    suffix = "independent-name.so"
    clients = [(src, "", "")]

    def edit(file, out, *roles):
        flags = [arg for role, value in roles for arg in ("--set-" + role, value)]
        quiet = root / "quiet-output"
        assert run(tool, *flags, "--output", quiet, file).stdout == b""
        printed = run(tool, "--print-needed", *flags, "--output", out, file)
        assert printed.stdout == b"qibold.so\n" and readings(out) == needed
        assert quiet.read_bytes() == out.read_bytes()
        names = dict(roles)
        for role, tag in (("soname", 14), ("rpath", 29)):
            expected = [names[role].encode()] if role in names else []
            assert names_for_tag(out, tag) == (expected,) * 3
            if expected:
                assert run(tool, "--print-" + role, out).stdout == expected[0] + b"\n"
        clients.append((out, names.get("soname", ""), names.get("rpath", "")))
        return out

    for role, sequence in product(("soname", "rpath"), (("old.so", "x"), (fresh, suffix))):
        file = src
        for name in sequence:
            file = edit(file, root / (role + "-" + name), (role, name))
    for name in ("qibold.so", "libold.so"):
        edit(src, root / ("rpath-" + name), ("rpath", name))
    roles = (("soname", fresh), ("rpath", suffix))
    joint = edit(src, root / "joint", *roles)
    reversed_argv = edit(src, root / "reversed-argv", *reversed(roles))
    assert joint.read_bytes() == reversed_argv.read_bytes()

    # Relative RUNPATHs resolve in the launch directory, separate from the provider.
    launch = root / "launch"
    launch.mkdir()
    for path in {path for _, _, path in clients if path}:
        (launch / path).mkdir()
        (launch / path / "libold.so").symlink_to(root / "libold.so")
    held_split_replacement(tool, root, launch, fresh)
    for present in (True, False):
        if not present:
            (root / "libold.so").unlink()
        for client, alias, path in clients:
            env = ENV if path else ENV | {"LD_LIBRARY_PATH": str(root)}
            for mode in (os.RTLD_LAZY, os.RTLD_NOW):
                cmd = [sys.executable, "-c", SPLIT_GUEST, client, str(mode), alias]
                proc = subprocess.run(cmd, cwd=launch, env=env, capture_output=True)
                if present:
                    assert (proc.returncode, proc.stdout) == (0, b"31\n"), (client, proc.stderr)
                else:
                    assert proc.returncode and b"libold.so" in proc.stderr, (client, proc)


def retained_path_boundary(tool, src, alias):
    data = bytearray(src.read_bytes())
    programs, *_ = directory(data)
    dyn, = (p for p in programs if p[0] == 2)
    rows = dynamic(data, dyn[2], dyn[5])
    bound, = (v for tag, v in rows if tag == 10)
    ordinal, = (i for i, (tag, _) in enumerate(rows) if tag == 29)
    altered, out = src.with_name("path-index.so"), src.with_name("first-soname.so")
    for index in (bound - 1, bound):
        struct.pack_into("<Q", data, dyn[2] + 16 * ordinal + 8, index)
        altered.write_bytes(data)
        def path_output(f):
            return subprocess.run([tool, "--print-rpath", f], env=ENV, capture_output=True)
        before = path_output(altered)
        valid = index < bound
        assert (before.returncode == 0) == valid
        if valid:
            assert before.stdout == b"\n"
        out.write_bytes(b"unpublished")
        edit = subprocess.run([tool, "--set-soname", alias, "--output", out, altered], env=ENV, capture_output=True)
        if edit.returncode:
            assert edit.returncode == 1 and not valid and out.read_bytes() == b"unpublished", edit
        else:
            assert run(tool, "--print-soname", out).stdout == alias.encode() + b"\n"
            after = path_output(out)
            assert (after.returncode == 0) == valid and after.stdout == before.stdout


def check(tool, root, path):
    package = root / "package"
    lib = package / "lib"
    lib.mkdir(parents=True)
    src, edited = lib / "original.so", lib / "edited.so"
    c = root / "subject.c"
    c.write_text('__attribute__((aligned(4096), visibility("default"))) const char immutable[4096] = {31};\n'
                 'int lookup_value(void) {return immutable[0];}\n')
    alias = "pkg-alias.so"
    run("cc", "-fuse-ld=bfd", "-shared", "-fPIC", "-O2", "-nostdlib", "-fno-asynchronous-unwind-tables",
        "-fno-unwind-tables", "-fno-stack-protector", "-Wl,-z,noseparate-code,--enable-new-dtags",
        *(["-Wl,-rpath," + path] if path else []), c, "-o", src)
    original = src.read_bytes()
    assert b"INTERP" not in run("readelf", "-lW", src).stdout
    assert b"(SONAME)" not in run("readelf", "-dW", src).stdout and alias.encode() + b"\0" not in original
    retained = [(b"RUNPATH", path.encode())] if path else []
    assert paths(src) == retained
    for print_flags in ([], ["--print-rpath", "--print-soname"]):
        cmd = run(tool, *print_flags, "--set-soname", alias, "--output", edited, src)
        assert cmd.stdout == ((path + "\n").encode() if print_flags else b"")
        if not print_flags:
            first = edited.read_bytes()
        else:
            assert edited.read_bytes() == first
    if path:
        retained_path_boundary(tool, src, alias)
    assert src.read_bytes() == original
    assert paths(edited) == retained
    assert run(tool, "--print-soname", edited).stdout == alias.encode() + b"\n"
    client = package / "client"
    run("cc", "-fuse-ld=bfd", "-Wl,-rpath,$ORIGIN/lib", "-x", "c", "-", "-x", "none", edited, "-o", client,
        input=b"extern int lookup_value(void); extern const char immutable[];\n"
              b"int main(void) { return lookup_value()!=31 || immutable[0]!=31; }")
    assert alias.encode() in tags(client)[0]
    (lib / alias).symlink_to(edited.name)
    moved = package.rename(root / "relocated")
    run(moved / "client")
    (moved / "lib" / alias).unlink()
    failed = subprocess.run([moved / "client"], env=ENV, capture_output=True)
    assert failed.returncode == 127 and alias.encode() in failed.stderr
    # A second public edit reads the first result and installs a resident suffix.
    next_file = moved / "lib" / "next.so"
    run(tool, "--set-soname", "alias.so", "--output", next_file, moved / "lib" / edited.name)
    assert run(tool, "--print-soname", next_file).stdout == b"alias.so\n"
    assert paths(next_file) == retained


if __name__ == "__main__":
    tool = Path(sys.argv[1]).resolve()
    for retained in ("", "kept.so"):
        with TemporaryDirectory(prefix="first-soname-") as work:
            check(tool, Path(work), retained)
    with TemporaryDirectory(prefix="first-name-split-") as work:
        split_first_names(tool, Path(work), Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else None)
