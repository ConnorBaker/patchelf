"""One stored NEEDED operand and a static filename use an independently named .dynstr."""
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
THEORY = HERE.parents[3] / "theory"
sys.path.insert(0, str(THEORY / "tests"))
from named_needed import COMMAND, ENV, OLD, READERS, calls, split_fixture


def inspect(raw):
    ps, ss = READERS["rows"](raw)
    fields, _, _, _, _, active = READERS["roots"](raw, ps, ss)
    names = ss[struct.unpack_from("<H", raw, 62)[0]][1][4]
    sections = {READERS["spelling"](raw, names+s[0]): (k, row, s) for k, (row, s) in enumerate(ss)}
    ordinal, _, named = sections[b".dynstr"]
    linked = ss[sections[b".dynamic"][2][6]][1]
    slot, = [v for tag, v, _ in fields if tag == 1]
    values = tuple(READERS["spelling"](p, slot) for p in
                   [active, raw[linked[4]:linked[4]+linked[5]], raw[named[4]:named[4]+named[5]]])
    return values, slot, ordinal, named, sections[b".symtab"]


def check(tmp):
    _, split, resident, _, _ = split_fixture(tmp)
    root, raw = split.parent, split.read_bytes()
    broad = THEORY.parent / "editor/.lake/build/bin/patchelf"
    values, former, ordinal, named, (_, row, syms) = inspect(raw)
    target = raw[named[4]:named[4]+named[5]].index(b"red\0")
    assert values == (OLD,)*3 and (former, target) == (15, 33)
    def edit(exe, src, old, new, ok=True):
        dst = root / "output"
        dst.write_bytes(b"unpublished")
        p = subprocess.run([exe, "--print-needed", "--replace-needed", old, new, "--output", dst, src], capture_output=True)
        assert p.stdout == old+b"\n" and p.returncode == (0 if ok else 1) and (ok or dst.read_bytes() == b"unpublished")
        return dst.read_bytes()
    def with_name(b, i, name):
        z = bytearray(b)
        z[named[4]+i:named[4]+i+len(name)+1] = name+b"\0"
        return bytes(z)
    assert with_name(edit(broad, split, OLD, b"box"), target, b"box") == edit(COMMAND, resident, OLD, b"box")

    source = bytearray(raw)
    struct.pack_into("<I", source, row+40, ordinal)
    records = range(syms[4], syms[4]+syms[5], syms[9])
    symbol = next(k for k in records if raw[k+4] & 15 == 4)
    for k in records:
        struct.pack_into("<I", source, k, target if k == symbol else 0)
    def file(name, data):
        f = root / name
        f.write_bytes(data)
        return f
    def read(f, values, dep_index, filename, file_index, provider):
        b = f.read_bytes()
        assert inspect(b)[:2] == (values, dep_index)
        assert subprocess.check_output([COMMAND, "--print-needed", f]) == values[2]+b"\n"
        line, = [s.split() for s in subprocess.check_output(["readelf", "-Ws", f]).splitlines()
                 if b" FILE " in s and s.split()[0] == f"{records.index(symbol)}:".encode()]
        assert line[-1] == filename and struct.unpack_from("<I", b, symbol)[0] == file_index
        assert calls(f, "x", True) == (provider, 46, 7)
    held = file("held.so", source)
    read(held, (OLD,)*3, former, b"red", target, 31)
    edit(COMMAND, held, OLD, b"box", False)
    changed = edit(broad, held, OLD, b"box")
    read(file("broader.so", changed), (b"box", b"box", b"red"), target, b"red", target, 79)
    naive = with_name(changed, target, b"box")
    read(file("naive.so", naive), (b"box",)*3, target, b"box", target, 79)
    joint = bytearray(with_name(naive, former, b"red"))
    struct.pack_into("<I", joint, symbol, former)
    assert [i for i, (a, b) in enumerate(zip(changed, joint, strict=True)) if a != b] == sorted(
        [*(named[4]+former+i for i in range(4)), *(named[4]+target+i for i in range(3)), symbol])
    assert sum(a != b for a, b in zip(source, joint, strict=True)) == 14
    result = file("joint.so", joint)
    read(result, (b"box",)*3, target, b"red", former, 79)
    provider = file("x", (root / "libold.so").read_bytes())
    again = edit(COMMAND, result, b"box", b"x")
    assert again == edit(broad, result, b"box", b"x")
    successor = file("next.so", again)
    read(successor, (b"x",)*3, 13, b"red", former, 31)
    provider.rename(root / "withdrawn")
    call = subprocess.run([sys.executable, "-c", "import ctypes,sys; ctypes.CDLL(sys.argv[1]).call()", successor],
                          env=ENV, capture_output=True)
    assert call.returncode and b"x: cannot open shared object file" in call.stderr
    edit(COMMAND, result, b"box", OLD, False)
    read(file("reverse.so", edit(broad, result, b"box", OLD)), (OLD, OLD, b"red"), former, b"red", former, 31)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-named-static-") as tmp:
        check(Path(tmp))
