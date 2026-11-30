"""First SONAME on an AArch64 Linux DSO built by GNU ld.bfd, exercised with glibc."""
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from conda_zstd import paths
from named_dependency import directory, dynamic, fixtures, names_for_tag, readings, string
from needed_wire import ENV, run, tags


def split_first_names(tool, root):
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
    guest = [sys.executable, "-c", "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).call())"]
    env = ENV | {"LD_LIBRARY_PATH": str(root)}
    clients = [src]
    for option, tag in (("soname", 14), ("rpath", 29)):
        file = src
        for name in ("old.so", "x"):
            out = root / (option + "-" + name)
            quiet = out.with_suffix(".quiet")
            assert run(tool, "--set-" + option, name, "--output", quiet, file).stdout == b""
            edit = run(tool, "--print-needed", "--set-" + option, name, "--output", out, file)
            assert quiet.read_bytes() == out.read_bytes()
            assert edit.stdout == b"qibold.so\n" and readings(out) == needed
            assert names_for_tag(out, tag) == ([name.encode()],) * 3
            assert run(tool, "--print-" + option, out).stdout == name.encode() + b"\n"
            clients.append(out)
            file = out
    for client in clients:
        assert subprocess.check_output([*guest, client], env=env) == b"31\n"
    (root / "libold.so").unlink()
    for client in clients:
        missing = subprocess.run([*guest, client], env=env, capture_output=True)
        assert missing.returncode and b"libold.so" in missing.stderr, (client, missing)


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
        split_first_names(tool, Path(work))
