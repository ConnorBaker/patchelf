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


def refuses(command, src, out, name):
    out.write_bytes(b"previous")
    result = subprocess.run([command, "--remove-needed", name, "--output", out, src], env=ENV, capture_output=True)
    assert result.returncode == 1 and result.stdout == b"" and out.read_bytes() == b"previous", result


def flagged_and_partial(command, src, out, before, after, call):
    data = src.read_bytes()
    _, sections, shoff, stride, labels = directory(data)
    table, = (s for s in sections if s[1] == 6)
    start, size = table[4:6]
    rows = dynamic(data, start, size)
    first, second = (i for i, row in enumerate(rows) if row[0] == 1)
    variant = src.with_name("variant.so")
    flag = 0x6ffffdfd  # DT_POSFLAG_1 with operand DF_P1_LAZYLOAD (1).

    def check_roles(file, names, flags):
        assert needed_names(file) == names
        raw = file.read_bytes()
        programs, sections, *_ = directory(raw)
        declared, = (s for s in sections if s[1] == 6)
        loaded, = (p for p in programs if p[0] == 2)
        for pos, extent in (declared[4:6], (loaded[2], loaded[5])):
            active = dynamic(raw, pos, extent)
            prior = [(0, 0)] + active
            seen = [a[1] if a[0] == flag else None for a, b in zip(prior, active) if b[0] == 1]
            assert seen == flags, (file, seen, flags)

    for sites in ((second,), (first, second)):
        marked = rows.copy()
        for i in reversed(sites):
            marked.insert(i, (flag, 1))
        wire = b"".join(struct.pack("<QQ", *row) for row in marked + [(0, 0)])
        end = start + len(wire)
        assert len(wire) <= size and data[start+16*len(rows):end] == bytes(16*(len(sites)+1))
        variant.write_bytes(data[:start] + wire + data[end:])
        check_roles(variant, before, [1 if first in sites else None, 1])
        call(variant, b"79")
        if first not in sites:  # Only the loaded survivor originally had LAZYLOAD.
            refuses(command, variant, out, "x")
        else:
            run(command, "--remove-needed", "x", "--output", out, variant)
            check_roles(out, after, [1])
            call(out, b"31")

    # End only the named pool immediately after p's NUL. The loader still sees both dependencies.
    named, = (i for i, s in enumerate(sections) if string(data, labels + s[0]) == b".dynstr")
    bound = rows[first][1] + len(before[0][0]) + 1
    assert bound <= rows[second][1] < sections[named][5]
    partial = bytearray(data)
    struct.pack_into("<Q", partial, shoff + named*stride + 32, bound)
    variant.write_bytes(partial)
    result = subprocess.run([command, "--print-needed", variant], env=ENV, capture_output=True)
    assert result.returncode == 1 and result.stdout == b"p\n" and result.stderr, result
    for name in ("x", "p"):
        refuses(command, variant, out, name)
    assert variant.read_bytes() == partial
    call(variant, b"79")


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
    if not keep:
        flagged_and_partial(command, src, out, before, after, call)
    # Removing p would require different survivor counts in one physical table.
    refuses(command, src, out, "p")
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
