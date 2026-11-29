"""Run with the selected executable to check ordered removal across distinct ELF name tables."""
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from named_dependency import directory, dynamic, fixtures, needed_names, string
from needed_wire import ENV, run

GUEST = """
import ctypes,sys
lib = ctypes.CDLL(sys.argv[1])
calls = [lib.call(), getattr(lib, "old.so")(), lib.x()]
if len(sys.argv) == 3:
    calls.append(lib.keep())
print(*calls)
"""


def original(root, keep):
    _, split = fixtures(root)
    raw = bytearray(split.read_bytes())
    _, sections, shoff, stride, labels = directory(raw)
    named, = (s for s in sections if string(raw, labels + s[0]) == b".dynstr")
    table, = (s for s in sections if s[1] == 6)
    linked = sections[table[6]]
    base, size = linked[4:6]
    # x is also an exported function name; o is a suffix of libold.so.
    pool = raw[base:base + size]
    x, o = (pool.index(s) for s in (b"x\0", b"o\0"))
    tail = b"k\0" if keep else b""
    extent = size + 2 + len(tail)
    assert extent <= named[5]
    assert base + extent <= min(s[4] for s in sections if s[4] > base and s[1] != 8)
    n = named[4]
    raw[n+x:n+x+2], raw[n+o:n+o+2] = b"p\0", b"x\0"
    raw[n+size:n+extent], raw[base+size:base+extent] = b"p\0" + tail, b"o\0" + tail
    struct.pack_into("<Q", raw, shoff + table[6]*stride + 32, extent)
    rows = dynamic(raw, table[4], table[5])
    for i, (tag, _) in enumerate(rows):
        if tag in (1, 10):
            struct.pack_into("<Q", raw, table[4] + 16*i + 8, x if tag == 1 else extent)
    extra = [o, size + 2] if keep else [o]
    end = table[4] + 16 * len(rows)
    blanks = bytes(16 * (len(extra) + 1))
    assert end + len(blanks) <= table[4] + table[5] and raw[end:end+len(blanks)] == blanks
    for i, index in enumerate(extra):
        struct.pack_into("<QQ", raw, end + 16*i, 1, index)
    split.write_bytes(raw)
    (root / "x").symlink_to("box")
    (root / "o").symlink_to("libold.so")
    if keep:
        run("cc", "-shared", "-nostdlib", "-fPIC", "-x", "c", "-", "-o", root / "k",
            input=b"int keep(void) { return 17; }")
    return split


def check(command, root, keep):
    src = original(root, keep)
    tail = [b"k"] if keep else []
    before = ([b"p", b"x"] + tail, [b"x", b"o"] + tail, [b"x", b"o"] + tail)
    after = tuple([name for name in view if name != b"x"] for view in before)
    assert needed_names(src) == before

    def call(file, answer=None, missing=None):
        args = [sys.executable, "-c", GUEST, file] + (["keep"] if keep else [])
        r = subprocess.run(args, env=ENV, capture_output=True)
        if missing:
            assert r.returncode and missing + b": cannot open" in r.stderr, r
        else:
            assert r.returncode == 0 and r.stdout.split() == [answer, b"46", b"7"] + ([b"17"] if keep else []), r

    call(src, b"79")
    out = root / "out"
    out.write_bytes(b"previous")
    # Removing p would require different survivor counts in one physical table.
    bad = subprocess.run([command, "--remove-needed", "p", "--output", out, src], env=ENV, capture_output=True)
    assert bad.returncode == 1 and out.read_bytes() == b"previous", bad
    assert run(command, "--print-needed", src).stdout.splitlines() == before[0]
    edit = run(command, "--print-needed", "--remove-needed", "x", "--output", out, src)
    assert edit.stdout.splitlines() == before[0] and needed_names(src) == before
    assert needed_names(out) == after and run(command, "--print-needed", out).stdout.splitlines() == after[0]
    bare = root / "bare"
    run(command, "--remove-needed", "x", "--output", bare, src)
    assert bare.read_bytes() == out.read_bytes()
    run(command, "--remove-needed", "x", bare)
    assert bare.read_bytes() == out.read_bytes()
    call(out, b"31")
    (root / "x").unlink()
    call(src, missing=b"x")
    call(out, b"31")
    last = "k" if keep else "o"
    (root / last).unlink()
    call(out, missing=last.encode())


if __name__ == "__main__":
    for keep in (False, True):
        with TemporaryDirectory(prefix="patchelf-ordered-needed-") as tmp:
            check(Path(sys.argv[1]).resolve(), Path(tmp), keep)
