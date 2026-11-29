"""Check the selected editor's dependency erasure against a symbol's ELF binding."""
import os
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from named_dependency import directory, dynamic, string
from needed_version import NEW, OLD, provider
from needed_wire import ENV, run, tags

NEEDED, SYMINFO, SYMINSZ, SYMINENT = 1, 0x6ffffeff, 0x6ffffdfe, 0x6ffffdff
SHT_SYMINFO, NONE, POSFLAG = 0x6ffffffc, 0xfffd, 0x6ffffdfd
GUEST = """
import ctypes as c, os, sys
ld = c.CDLL(None)
ld.dlopen.argtypes = [c.c_char_p, c.c_int]
ld.dlopen.restype = c.c_void_p
ld.dlvsym.argtypes = [c.c_void_p, c.c_char_p, c.c_char_p]
ld.dlvsym.restype = c.c_void_p
ld.dlerror.restype = c.c_char_p
h = ld.dlopen(os.fsencode(sys.argv[1]), int(sys.argv[2]))
if not h:
    raise OSError(ld.dlerror().decode())
answer = ld.dlvsym(h, b'answer', b'PACKAGE_1')
link = c.c_void_p()
assert answer and ld.dlinfo(c.c_void_p(h), 2, c.byref(link)) == 0
base = c.c_size_t.from_address(link.value).value
if len(sys.argv) > 4:
    dynamic = (c.c_void_p * 3).from_address(link.value)[2]
    tail = (c.c_uint64 * 2).from_address(dynamic + int(sys.argv[4]))
    assert tuple(tail) == (1, int(sys.argv[5]))
slot = c.c_void_p.from_address(base + int(sys.argv[3], 16))
assert (slot.value == answer) == (int(sys.argv[2]) == os.RTLD_NOW)
assert c.CDLL(None, handle=h).call() == 31 and slot.value == answer
"""


def answer_ordinal(raw, syms, strs, count):
    found, = (i for i in range(count)
              if string(raw, strs + struct.unpack_from("<I", raw, syms + 24*i)[0]) == b"answer")
    return found


def fixture(root, bound, runtime, second_flag=None):
    provider(root, NEW, 79, "OTHER")
    provider(root, OLD, 31, "PACKAGE_1")
    src = root / "requester.so"
    run("cc", "-s", "-nostdlib", "-shared", "-fPIC", "-Wl,--no-as-needed,-rpath,$ORIGIN",
        *(["-Wl,--spare-dynamic-tags=8"] if second_flag is not None else []),
        "-x", "c", "-", "-L" + str(root), "-lold", "-lnew", "-o", src, input=b"""
        extern int answer(void);
        int call(void) { return answer(); }
        __asm__(".pushsection .binding_info,\\"a\\"\\n.balign 4\\n.space 64\\n.popsection");
        """)
    raw = bytearray(src.read_bytes())
    _, ss, shoff, stride, labels = directory(raw)
    marker, = (i for i, s in enumerate(ss) if string(raw, labels + s[0]) == b".binding_info")
    syms, = (i for i, s in enumerate(ss) if s[1] == 11)
    dt, = (i for i, s in enumerate(ss) if s[1] == 6)
    assert all(s[1] != 2 for s in ss)  # Linker-stripped, with DYNSYM intact.
    symbols, tab, storage = ss[syms], ss[dt], ss[marker]
    table = dynamic(raw, tab[4], tab[5])
    assert [t for t, _ in table[:3]] == [NEEDED, NEEDED, 29]
    old, new, path = table[:3]
    if second_flag is None:
        table[:3] = [new, path, old]
    else:
        table[:3] = [(POSFLAG, 4), new, (POSFLAG, 1), old, (POSFLAG, second_flag), old, path]
    count = symbols[5] // symbols[9]
    assert 4*count <= storage[5]
    answer = answer_ordinal(raw, symbols[4], ss[symbols[6]][4], count)
    info = struct.pack("<HH", 1, 0) + struct.pack("<HH", NONE, 0) * (count - 1)
    raw[storage[4]:storage[4] + len(info)] = info
    struct.pack_into("<HH", raw, storage[4] + 4*answer, bound, int(bound != NONE))
    if runtime:
        table += [(SYMINFO, storage[3]), (SYMINSZ, 4*count), (SYMINENT, 4)]
    else:
        label = labels + storage[0]
        raw[label:label + len(b".binding_info")] = b".SUNW_syminfo"
        base = shoff + marker*stride
        struct.pack_into("<I", raw, base + 4, SHT_SYMINFO)
        struct.pack_into("<QIIQQ", raw, base + 32, 4*count, syms, dt, 4, 4)
    assert (len(table) + 1)*16 <= tab[5]
    for i, row in enumerate(table + [(0, 0)]):
        struct.pack_into("<QQ", raw, tab[4] + 16*i, *row)
    src.write_bytes(raw)
    return src


def binding(file, runtime):
    raw = file.read_bytes()
    ph, ss, *_ = directory(raw)
    def mapped(va, size):
        p, = (p for p in ph if p[0] == 1 and p[3] <= va and va+size <= p[3]+p[5])
        return p[2] + va-p[3]
    if runtime:
        assert all(s[1] != SHT_SYMINFO for s in ss)
        p, = (p for p in ph if p[0] == 2)
        rows = dynamic(raw, mapped(p[3], p[5]), p[5])
        d = dict(rows)
        base, extent = mapped(d[SYMINFO], d[SYMINSZ]), d[SYMINSZ]
        assert d[SYMINENT] == 4 and d[11] == 24
        syms, strs = mapped(d[6], 24*(extent//4)), mapped(d[5], d[10])
    else:
        info, = (s for s in ss if s[1] == SHT_SYMINFO)
        tab, sym = ss[info[7]], ss[info[6]]
        assert tab[1] == 6 and sym[1] == 11 and info[9] == 4 and sym[9] == 24
        rows = dynamic(raw, tab[4], tab[5])
        base, extent, syms, strs = info[4], info[5], sym[4], ss[sym[6]][4]
    i = answer_ordinal(raw, syms, strs, extent // 4)
    ordinal, flags = struct.unpack_from("<HH", raw, base + 4*i)
    def modifier(i):
        return rows[i-1][1] if i and rows[i-1][0] == POSFLAG else None
    modifiers = [modifier(i) for i, (tag, _) in enumerate(rows) if tag == NEEDED]
    if ordinal >= 0xff00:
        return (ordinal, flags), modifiers
    tag, index = rows[ordinal]
    assert tag == NEEDED, (ordinal, tag)
    return (string(raw, strs + index), flags, modifier(ordinal)), modifiers


def observable_tail(src):
    raw = bytearray(src.read_bytes())
    ph, sections, table, stride, _ = directory(raw)
    index, section = next((i, s) for i, s in enumerate(sections) if s[1] == 6)
    segment, = (p for p in ph if p[0] == 2)
    assert (section[4], section[5]) == (segment[2], segment[5])
    rows = dynamic(raw, section[4], section[5])
    stop = 16 * (len(rows) + 1)
    assert stop + 16 <= section[5]
    strings = sections[section[6]][4]
    operand, = (v for tag, v in rows if tag == NEEDED and string(raw, strings + v) == NEW.encode())
    # The section ends with DT_NULL. The larger segment retains a separately observed pair.
    struct.pack_into("<Q", raw, table + index * stride + 32, stop)
    struct.pack_into("<QQ", raw, section[4] + stop, NEEDED, operand)
    src.write_bytes(raw)
    return [str(stop), str(operand)]


def check(command, root, bound, runtime, watch_tail=False, second_flag=None):
    src = fixture(root, bound, runtime, second_flag)
    watch = observable_tail(src) if watch_tail else []
    if watch:
        copy = root / "copy"
        run(command, "--remove-needed", "absent.so", "--output", copy, src)
        assert copy.read_bytes() == src.read_bytes()
    expected = (NONE, 0) if bound == NONE else (OLD.encode(), 1, 1 if second_flag is not None else None)
    survivors = [OLD.encode()] * (2 if second_flag is not None else 1)
    before = [NEW.encode(), *survivors]
    previous = None
    listed = []
    for file, operation, needed, path in (
        (src, [], before, b"$ORIGIN"),
        (root / "removed", ["--remove-needed", NEW], survivors, b"$ORIGIN"),
        (root / "pathless", ["--remove-rpath"], survivors, b""),
    ):
        if previous:
            edit = run(command, "--print-needed", *operation, "--output", file, previous)
            assert edit.stdout.splitlines() == listed
        if previous and (watch or second_flag is not None):
            quiet = root / "quiet"
            assert not run(command, *operation, "--output", quiet, previous).stdout
            assert quiet.read_bytes() == file.read_bytes()
        assert tags(file)[0] == needed
        actual, modifiers = binding(file, runtime)
        assert actual == expected, (file, actual, expected)
        if second_flag is not None:
            assert modifiers == ([4] if file == src else []) + [1, second_flag]
        assert run(command, "--print-rpath", file).stdout == path + b"\n"
        rel, = (r.split()[0] for r in run("readelf", "-rW", file).stdout.splitlines()
                if b"JUMP_SLOT" in r and b"answer@PACKAGE_1" in r)
        for mode in (os.RTLD_LAZY, os.RTLD_NOW):
            guest = [sys.executable, "-c", GUEST, file, str(mode), rel, *watch]
            subprocess.run(guest, env=ENV | {"LD_LIBRARY_PATH": str(root)}, check=True)
            if path:
                run(*guest)  # $ORIGIN suffices without the explicit provider directory.
            else:
                missing = subprocess.run(guest, env=ENV, capture_output=True)
                assert missing.returncode and b"libold.so: cannot open" in missing.stderr
        if (watch or second_flag is not None) and file == src:
            (root / NEW).rename(root / "withdrawn-provider")
            for mode in (os.RTLD_LAZY, os.RTLD_NOW):
                original = subprocess.run([sys.executable, "-c", GUEST, src, str(mode), rel, *watch],
                                          env=ENV, capture_output=True)
                assert original.returncode and b"libnew.so: cannot open" in original.stderr
        previous, listed = file, needed


if __name__ == "__main__":
    for bound, runtime in ((2, False), (NONE, False), (2, True)):
        with TemporaryDirectory() as tmp:
            check(Path(sys.argv[1]).resolve(), Path(tmp), bound, runtime)
    with TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp), 2, True, watch_tail=True)
    # For answer bound to ordinal 3, the first of two identical names has POSFLAG 1.
    for bound, runtime, second in ((3, False, 2), (3, True, 2), (3, False, 1), (NONE, False, 2)):
        with TemporaryDirectory() as tmp:
            check(Path(sys.argv[1]).resolve(), Path(tmp), bound, runtime, second_flag=second)
