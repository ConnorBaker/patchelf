"""First SONAME on an AArch64 Linux DSO built by GNU ld.bfd, exercised with glibc."""
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from conda_zstd import paths
from named_dependency import directory, dynamic
from needed_wire import ENV, run, tags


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
    for retained in ("", "kept.so"):
        with TemporaryDirectory(prefix="first-soname-") as work:
            check(Path(sys.argv[1]).resolve(), Path(work), retained)
