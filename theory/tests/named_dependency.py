"""Check one DT_NEEDED through named, section-linked and loader string tables."""
import argparse
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from needed_wire import ENV, run


def directory(data):
    assert data[:6] == b"\x7fELF\x02\x01"  # ELF64 little endian
    phoff, shoff = struct.unpack_from("<QQ", data, 32)
    phsize, phnum, shsize, shnum, names = struct.unpack_from("<5H", data, 54)
    programs = [struct.unpack_from("<II6Q", data, phoff + i * phsize) for i in range(phnum)]
    sections = [struct.unpack_from("<II4QII2Q", data, shoff + i * shsize) for i in range(shnum)]
    return programs, sections, shoff, shsize, sections[names][4]


def string(data, pos):
    return data[pos:data.index(b"\0", pos)]


def dynamic(data, offset, size):
    fields = []
    for tag, value in struct.iter_unpack("<QQ", data[offset:offset + size]):
        if tag == 0:
            return fields
        fields.append((tag, value))
    raise AssertionError("unterminated DYNAMIC")


def readings(file):
    data = file.read_bytes()
    programs, sections, _, _, labels = directory(data)
    named, = (s for s in sections if string(data, labels + s[0]) == b".dynstr")
    table, = (s for s in sections if s[1] == 6)  # SHT_DYNAMIC
    linked = sections[table[6]]
    named_fields = dynamic(data, table[4], table[5])
    segment, = (p for p in programs if p[0] == 2)  # PT_DYNAMIC
    loader_fields = dynamic(data, segment[2], segment[5])
    address, = (v for t, v in loader_fields if t == 5)
    bound, = (v for t, v in loader_fields if t == 10)
    load, = (p for p in programs if p[0] == 1 and p[3] <= address and address + bound <= p[3] + p[5])
    origin = load[2] + address - load[3]

    def needed(offset, size, fields):
        index, = (v for t, v in fields if t == 1)
        return string(data[offset:offset + size], index)

    return (needed(named[4], named[5], named_fields), needed(linked[4], linked[5], named_fields),
            needed(origin, bound, loader_fields))


def fixtures(root):
    for name, value in (("libold.so", 31), ("box", 79)):
        run("cc", "-nostdlib", "-shared", "-fPIC", "-Wl,-soname," + name, "-x", "c", "-",
            "-o", root / name, input=f"int answer(void) {{ return {value}; }}".encode())
    source = root / "source.so"
    run("cc", "-nostdlib", "-shared", "-fPIC", "-fuse-ld=bfd", "-Wl,--build-id=none,--hash-style=both,-rpath,$ORIGIN",
        "-x", "c", "-", "-L" + str(root), "-lold", "-o", source, input=b"""
        extern int answer(void); int call(void) { return answer(); }
        int alias(void) __asm__("old.so"); int alias(void) { return 46; } int x(void) { return 7; }
        """)
    pool = root / "strings"
    run("objcopy", "--dump-section", f".dynstr={pool}", source, root / "discard")
    pool.write_bytes(pool.read_bytes() + b"red\0")
    control, split = root / "control.so", root / "split.so"
    run("objcopy", "--add-section", f".shadow={pool}", source, control)
    data = bytearray(control.read_bytes())
    _, sections, base, stride, labels = directory(data)
    names = {bytes(string(data, labels + s[0])): (base + i * stride, s[0]) for i, s in enumerate(sections)}
    start = labels + names[b".dynsym"][1]
    data[start:start + 7] = b".lookup"  # Its sh_link still elects the original pool.
    control.write_bytes(data)
    real, real_name = names[b".dynstr"]
    shadow, shadow_name = names[b".shadow"]
    struct.pack_into("<I", data, real, shadow_name)
    struct.pack_into("<II", data, shadow, real_name, 3)  # Non-ALLOC named SHT_STRTAB
    split.write_bytes(data)
    return control, split


def observe(command, file):
    printed = run(command, "--print-needed", file).stdout
    call = 'import ctypes,sys; d=ctypes.CDLL(sys.argv[1]); print(d.call(),getattr(d,"old.so")())'
    return printed, readings(file), run(sys.executable, "-c", call, file).stdout


def static_case(split, output):
    data = bytearray(split.read_bytes())
    _, ss, base, stride, labels = directory(data)
    owner, = (i for i, s in enumerate(ss) if string(data, labels+s[0]) == b".dynstr")
    idx, = (i for i, s in enumerate(ss) if s[1] == 2)  # SHT_SYMTAB
    sym, pool = ss[idx], ss[owner]
    rows = range(sym[4], sym[4]+sym[5], sym[9])
    ordinal = next(i for i, at in enumerate(rows) if data[at+4] & 15 == 4)  # STT_FILE
    name = data[pool[4]:pool[4]+pool[5]].index(b"red\0")
    struct.pack_into("<I", data, base+idx*stride+40, owner)
    for i, at in enumerate(rows):
        struct.pack_into("<I", data, at, name if i == ordinal else 0)
    output.write_bytes(data)
    return ordinal


def filename(file, ordinal):
    data = file.read_bytes()
    sections = directory(data)[1]
    sym, = (s for s in sections if s[1] == 2)
    pool = sections[sym[6]]
    row = sym[4]+ordinal*sym[9]
    assert sym[9] == 24 and row+24 <= sym[4]+sym[5] and data[row+4] & 15 == 4 and pool[1] == 3
    index, = struct.unpack_from("<I", data, row)
    return string(data[pool[4]:pool[4]+pool[5]], index)


def check(command, root):
    control, split = fixtures(root)
    held = root / "static-file.so"
    ordinal = static_case(split, held)
    assert filename(held, ordinal) == b"red"
    (root / "x").write_bytes((root / "libold.so").read_bytes())
    def edit(source, out, old, new, value):
        original = source.read_bytes()
        out.write_bytes(b"prior publication")
        result = subprocess.run([command, "--print-needed", "--replace-needed", old, new, "--output", out, source],
                                env=ENV, capture_output=True)
        assert source.read_bytes() == original and result.stdout == old+b"\n"
        if result.returncode:
            assert result.returncode == 1 and out.read_bytes() == b"prior publication", result
            assert source == split, result
        else:
            actual = observe(command, out)
            assert actual == (new+b"\n", (new,) * 3, f"{value} 46\n".encode()), (source.name, actual)
        print(source.name, "refused, prior output preserved" if result.returncode else "published")
    out = root / "edited.so"
    for source in (control, split, held):
        assert observe(command, source) == (b"libold.so\n", (b"libold.so",) * 3, b"31 46\n")
        edit(source, out, b"libold.so", b"box", 79)
        if source == held:
            assert filename(out, ordinal) == b"red"
            again = root / "again.so"
            edit(out, again, b"box", b"x", 31)
            assert filename(again, ordinal) == b"red"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        check(args.command.resolve(), Path(tmp))
