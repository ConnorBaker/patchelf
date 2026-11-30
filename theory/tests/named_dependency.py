"""Check one DT_NEEDED through named, section-linked and loader string tables."""
import argparse
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from needed_version import NEW, OLD, build, provider
from needed_wire import ENV, run, tags


def directory(data):
    assert data[:4] == b"\x7fELF" and data[5] == 1
    if data[4] == 1:  # Normalize ELF32 program headers to ELF64 field order.
        phoff, shoff = struct.unpack_from("<II", data, 28)
        phsize, phnum, shsize, shnum, names = struct.unpack_from("<5H", data, 42)
        programs = [(t, flags, off, va, pa, fs, ms, align)
                    for t, off, va, pa, fs, ms, flags, align in
                    (struct.unpack_from("<8I", data, phoff + i * phsize) for i in range(phnum))]
        section_format = "<10I"
    else:
        assert data[4] == 2
        phoff, shoff = struct.unpack_from("<QQ", data, 32)
        phsize, phnum, shsize, shnum, names = struct.unpack_from("<5H", data, 54)
        programs = [struct.unpack_from("<II6Q", data, phoff + i * phsize) for i in range(phnum)]
        section_format = "<II4QII2Q"
    sections = [struct.unpack_from(section_format, data, shoff + i * shsize) for i in range(shnum)]
    return programs, sections, shoff, shsize, sections[names][4]


def string(data, pos):
    return data[pos:data.index(b"\0", pos)]


def dynamic(data, offset, size):
    fields = []
    for tag, value in struct.iter_unpack("<II" if data[4] == 1 else "<QQ", data[offset:offset + size]):
        if tag == 0:
            return fields
        fields.append((tag, value))
    raise AssertionError("unterminated DYNAMIC")


def names_for_tag(file, wanted):
    data = file.read_bytes()
    programs, sections, _, _, labels = directory(data)
    def named_section(name):
        section, = (s for s in sections if string(data, labels + s[0]) == name)
        return section

    named = named_section(b".dynstr")
    named_table = named_section(b".dynamic")
    table, = (s for s in sections if s[1] == 6)  # SHT_DYNAMIC
    linked = sections[table[6]]
    named_fields = dynamic(data, named_table[4], named_table[5])
    linked_fields = dynamic(data, table[4], table[5])
    segment, = (p for p in programs if p[0] == 2)  # PT_DYNAMIC
    loader_fields = dynamic(data, segment[2], segment[5])
    address, = (v for t, v in loader_fields if t == 5)
    bound, = (v for t, v in loader_fields if t == 10)
    load, = (p for p in programs if p[0] == 1 and p[3] <= address and address + bound <= p[3] + p[5])
    origin = load[2] + address - load[3]

    def names(offset, size, fields):
        pool = data[offset:offset + size]
        return [string(pool, index) for tag, index in fields if tag == wanted]

    return (names(named[4], named[5], named_fields), names(linked[4], linked[5], linked_fields),
            names(origin, bound, loader_fields))


def needed_names(file):
    return names_for_tag(file, 1)


def readings(file):
    names = needed_names(file)
    assert all(len(view) == 1 for view in names)
    return tuple(view[0] for view in names)


def linked_package(root, runpath, *link_flags):
    for name, value in (("libold.so", 31), ("box", 79)):
        run("cc", "-nostdlib", "-shared", "-fPIC", "-Wl,-soname," + name, "-x", "c", "-",
            "-o", root / name, input=f"int answer(void) {{ return {value}; }}".encode())
    source = root / "source.so"
    run("cc", "-nostdlib", "-shared", "-fPIC", "-fuse-ld=bfd", "-Wl,--build-id=none,--hash-style=both",
        *(["-Wl,-rpath," + runpath] if runpath is not None else []),
        *link_flags, "-x", "c", "-", "-L" + str(root), "-lold", "-o", source, input=b"""
        extern int answer(void); int call(void) { return answer(); }
        int alias(void) __asm__("old.so"); int alias(void) { return 46; } int x(void) { return 7; }
        """)
    return source


def fixtures(root, runpath="$ORIGIN"):
    source = linked_package(root, runpath)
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


def observe(command, file, cwd=None):
    printed = run(command, "--print-needed", file).stdout
    call = 'import ctypes,sys; d=ctypes.CDLL(sys.argv[1]); print(d.call(),getattr(d,"old.so")())'
    return printed, readings(file), run(sys.executable, "-c", call, file, cwd=cwd).stdout


def static_case(split, output, spelling=b"red"):
    data = bytearray(split.read_bytes())
    _, ss, base, stride, labels = directory(data)
    owner, = (i for i, s in enumerate(ss) if string(data, labels+s[0]) == b".dynstr")
    idx, = (i for i, s in enumerate(ss) if s[1] == 2)  # SHT_SYMTAB
    sym, pool = ss[idx], ss[owner]
    rows = range(sym[4], sym[4]+sym[5], sym[9])
    ordinal = next(i for i, at in enumerate(rows) if data[at+4] & 15 == 4)  # STT_FILE
    name = data[pool[4]:pool[4]+pool[5]].index(spelling + b"\0")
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

    # The named table keeps qibold.so while the loader switches to x, a name also used by an export.
    data = bytearray(held.read_bytes())
    _, sections, _, _, labels = directory(data)
    named, = (s for s in sections if string(data, labels + s[0]) == b".dynstr")
    data[data.index(b"libold.so\0", named[4], named[4] + named[5])] = ord("q")
    held.write_bytes(data)
    (root / "x").write_bytes((root / "box").read_bytes())
    static = run("nm", "-aj", held).stdout
    get_x = "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).x())"

    def retained(loader, value):
        assert observe(command, held) == (b"qibold.so\n", (b"qibold.so", loader, loader),
                                          f"{value} 46\n".encode())
        assert tags(held)[0] == [b"qibold.so"] and filename(held, ordinal) == b"red"
        assert run("nm", "-aj", held).stdout == static
        assert run(sys.executable, "-c", get_x, held).stdout == b"7\n"

    retained(b"libold.so", 31)
    run(command, "--replace-needed", "libold.so", "x", held)
    retained(b"x", 79)
    run(command, "--replace-needed", "x", "libold.so", held)
    retained(b"libold.so", 31)


def released_name(command, root):
    """Replace the section-selected name while retaining the loader's name and a live export."""
    _, split = fixtures(root, "$ORIGIN:" + "p" * 96)
    (root / "x").write_bytes((root / "libold.so").read_bytes())
    raw = bytearray(split.read_bytes())
    programs, sections, _, _, labels = directory(raw)
    named, = (s for s in sections if string(raw, labels + s[0]) == b".dynstr")
    table, = (s for s in sections if s[1] == 6)
    linked = sections[table[6]]
    needed, = (table[4] + 16*i + 8 for i, (tag, _) in enumerate(dynamic(raw, table[4], table[5])) if tag == 1)

    # Shorten RUNPATH to $ORIGIN, then use its former suffix as two distinct pools.
    for pool in (linked, named):
        start, size = pool[4:6]
        assert raw[start + 64:start + 74] == b"p" * 10
        raw[start + raw[start:start + size].index(b"$ORIGIN:") + 7] = 0
    raw[linked[4] + 64:linked[4] + 73] = b"box\0pbox\0"
    raw[named[4] + 64:named[4] + 74] = b"libold.so\0"
    struct.pack_into("<Q", raw, needed, 64)

    # The last file-backed page maps the named bytes beyond the nominal LOAD extent.
    load = [ph for ph in programs if ph[0] == 1][-1]
    offset = named[4] + 64
    end = load[2] + load[5]
    assert load[5] == load[6] and end <= offset < (end + 4095) // 4096 * 4096 - 4
    read_export = """import ctypes as c, sys
library = c.CDLL(sys.argv[1])
info = (c.c_void_p * 4)()
assert c.CDLL(None).dladdr(c.cast(library.call, c.c_void_p), c.byref(info))
address = c.cast(library.x, c.c_void_p).value
assert address == int(sys.argv[2])
print(c.c_ubyte.from_address(info[1] + address).value)"""
    def pin_byte(shift):
        address = load[3] + offset - load[2] + shift
        for symbols in (s for s in sections if s[1] in (2, 11)):
            strings = sections[symbols[6]][4]
            for row in range(symbols[4], symbols[4] + symbols[5], symbols[9]):
                index, = struct.unpack_from("<I", raw, row)
                if string(raw, strings + index) == b"x":
                    struct.pack_into("<BBHQQ", raw, row + 4, 17, 0, 0xfff1, address, 1)
        return address

    def replace(source, old, new):
        edited, bare = root / (new.decode() + ".edited"), root / "bare.so"
        for flags, dest in [([], bare), (["--print-needed"], edited)]:
            result = run(command, *flags, "--replace-needed", old, new, "--output", dest, source)
            assert result.stdout == (old + b"\n" if flags else b"")
        assert bare.read_bytes() == edited.read_bytes()
        return edited

    for shift in (0, 4):
        address = pin_byte(shift)
        source = root / "input.so"
        source.write_bytes(raw)
        assert observe(command, source) == (b"libold.so\n", (b"libold.so", b"box", b"box"), b"79 46\n")
        assert run(sys.executable, "-c", read_export, source, str(address)).stdout == b"108\n"
        for old, new, answer in [(b"libold.so", b"box", 79), (b"box", b"x", 31)]:
            edited = replace(source, old, new)
            assert observe(command, edited) == (new + b"\n", (new,) * 3, f"{answer} 46\n".encode())
            assert run(sys.executable, "-c", read_export, edited, str(address)).stdout == b"108\n"
            source = edited

    # The shorter wire releases seven bytes. The retained "so\0" suffix already agrees.
    address = pin_byte(7)
    raw[offset] = ord("q")  # Only the named view reads qibold.so.
    source = root / "suffix-input.so"
    source.write_bytes(raw)
    short = replace(source, b"qibold.so", b"old.so")
    restored = replace(short, b"old.so", b"qibold.so")
    for file, name in ((source, b"qibold.so"), (short, b"old.so"), (restored, b"qibold.so")):
        assert observe(command, file) == (name + b"\n", (name, b"box", b"box"), b"79 46\n")
        assert run(sys.executable, "-c", read_export, file, str(address)).stdout == b"115\n"

    # The loader reads x for both NEEDED and RUNPATH. The named path reads the
    # suffix "red" of "oldred". Its index can move while both path readings stay.
    path_word, = (table[4] + 16*i + 8 for i, (tag, _) in enumerate(dynamic(raw, table[4], table[5])) if tag == 29)
    struct.pack_into("<Q", raw, path_word, 67)
    raw[linked[4]+64:linked[4]+76] = b"x\0.x\0...x\0.."
    raw[named[4]+64:named[4]+76] = b"oldred\0\0red\0"
    address = pin_byte(0)
    source = root / "retained-path.so"
    source.write_bytes(raw)
    cwd = root / "lookup"
    provider = cwd / "x" / "x"
    provider.parent.mkdir(parents=True)
    provider.write_bytes((root / "box").read_bytes())
    edited = replace(source, b"oldred", b"box")
    for file, name in [(source, b"oldred"), (edited, b"box")]:
        assert observe(command, file, cwd) == (name + b"\n", (name, b"x", b"x"), b"79 46\n")
        assert run(command, "--print-rpath", file).stdout == b"red\n"
        assert run(sys.executable, "-c", read_export, file, str(address), cwd=cwd).stdout == b"111\n"
    provider.rename(cwd / "withdrawn")
    missing = subprocess.run([sys.executable, "-c", read_export, edited, str(address)], env=ENV, cwd=cwd, capture_output=True)
    assert missing.returncode != 0 and b"x: cannot open shared object file" in missing.stderr


def versioned_removal(editor, root):
    """The mapped version-name index aliases the first DYNAMIC tag or has separate backing."""
    seed = build(root, version="call").read_bytes()
    provider(root, NEW, 79, "UNRELATED")  # Only libold.so can supply answer@call.
    programs, sections, *_ = directory(seed)
    dyn, = [s for s in sections if s[1] == 6]
    sym, = [s for s in sections if s[1] == 11]
    need, = [s[4] for s in sections if s[1] == 0x6ffffffe]
    strings, length = sections[dyn[6]][4:6]
    old_pool = seed[strings:strings + length]
    table = dyn[4]
    i, = [i for i, p in enumerate(programs) if p[0] == 1 and p[2] == table]
    _, _, off, va, pa, size, mem, _ = programs[i]
    ph = struct.unpack_from("<Q", seed, 32)[0] + i * struct.unpack_from("<H", seed, 54)[0]
    original = dynamic(seed, table, dyn[5])
    assert [tag for tag, _ in original[:2]] == [1, 29]
    assert off >= 96 and not any(seed[off-96:off]) and 16 * (len(original) + 2) <= dyn[5]
    names = [NEW.encode(), OLD.encode(), b"$ORIGIN", b"call", b"answer"]
    src, dst, following = (root / name for name in ("client.so", "published.so", "following.so"))

    def call(file):
        guest = "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).call())"
        env = ENV | {"LD_LIBRARY_PATH": str(root)}
        return subprocess.check_output([sys.executable, "-c", guest, file], env=env)

    def observe(file, needed, path):
        assert tags(file)[0] == needed
        data = file.read_bytes()
        segment, = [p for p in directory(data)[0] if p[0] == 2]
        assert [t for t, _ in dynamic(data, segment[2], segment[5]) if t in (15, 29)] == path
        assert call(file) == b"31\n"

    for path_first in (False, True):
        # The active first tag is also a valid vna_name index, 29 or 1.
        ordered = names if path_first else names[3:] + names[:3]
        pool = b"\0" + b"\0".join(ordered) + b"\0"
        def index(name):
            return pool.index(name + b"\0")
        assert len(pool) == len(old_pool) and index(b"call") == (29 if path_first else 1)
        wire = bytearray(seed)
        wire[strings:strings + length] = pool
        for word in range(sym[4], sym[4] + sym[5], sym[9]):
            old_index, = struct.unpack_from("<I", seed, word)
            struct.pack_into("<I", wire, word, index(string(old_pool, old_index)) if old_index else 0)
        # Extend the data LOAD over checked padding. Build a mapped Verneed with two
        # equivalent Vernaux records. Only the second record shares its index with a tag.
        struct.pack_into("<5Q", wire, ph + 8, off - 96, va - 96, pa - 96, size + 96, mem + 96)
        head = table - 80
        struct.pack_into("<I", wire, need + 4, index(OLD.encode()))
        struct.pack_into("<I", wire, need + 24, index(b"call"))
        wire[head:head+16] = wire[need:need+16]
        for aux in (table - 32, table - 8):
            wire[aux:aux+16] = wire[need+16:need+32]
        needed, search = (1, index(NEW.encode())), (29, index(b"$ORIGIN"))
        rows = [search, needed] if path_first else [needed, search]
        rows += [(1, index(OLD.encode()))] + original[2:] + [(0, 0)]
        for n, (tag, val) in enumerate(rows):
            struct.pack_into("<QQ", wire, table + 16*n, tag, va - 80 if tag == 0x6ffffffe else val)

        remove_lib, remove_path = ["--remove-needed", NEW], ["--remove-rpath"]
        first, second = (remove_path, remove_lib) if path_first else (remove_lib, remove_path)
        before = [NEW.encode(), OLD.encode()]
        kept = before if path_first else [OLD.encode()]
        for aux_offset in (48, 72):
            struct.pack_into("<I", wire, head + 8, aux_offset)
            src.write_bytes(wire)
            observe(src, before, [29])
            dst.unlink(missing_ok=True)
            following.unlink(missing_ok=True)
            result = run(editor, "--print-rpath", "--print-needed", *first, "--output", dst, src)
            assert result.stdout.splitlines() == [b"$ORIGIN", *before]
            observe(dst, kept, [] if path_first else [29])
            result = run(editor, "--print-needed", *second, "--output", following, dst)
            assert result.stdout.splitlines() == kept
            observe(following, [OLD.encode()], [])


def named_extents(command, root):
    source = linked_package(root, "$ORIGIN", "-Wl,-soname,libreader.so")
    guest = "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).call())"
    marker, client, moved = (root / n for n in ("metadata", "client.so", "relocated"))
    moved.mkdir()
    provider, out = moved / "libold.so", moved / "output.so"
    provider.hardlink_to(root / "libold.so")
    marker.write_bytes(b"metadata")
    run("objcopy", "--add-section", f".unread={marker}", source, client)
    original = client.read_bytes()
    _, sections, base, stride, labels = directory(original)
    word, pos = ("<I", 16) if original[4] == 1 else ("<Q", 24)
    for name in (b".unread", b".dynstr"):
        row, = (i for i, s in enumerate(sections) if string(original, labels + s[0]) == name)
        data = bytearray(original)
        struct.pack_into(word, data, base + row * stride + pos, len(data) + 32)
        client.write_bytes(data)
        assert run(sys.executable, "-c", guest, client).stdout == b"31\n"
        out.write_bytes(b"prior destination")
        args = [command, "--print-needed", "--print-rpath", "--print-soname", "--output", out, client]
        result = subprocess.run(args, env=ENV, capture_output=True)
        if name == b".unread":
            assert (result.returncode, result.stdout, result.stderr) == (0, b"libreader.so\n$ORIGIN\nlibold.so\n", b""), result
            assert out.read_bytes() == data and run(sys.executable, "-c", guest, out).stdout == b"31\n"
            provider.unlink()
            missing = subprocess.run([sys.executable, "-c", guest, out], env=ENV, capture_output=True)
            assert missing.returncode and b"libold.so" in missing.stderr, missing
        else:
            assert result.returncode == 1 and not result.stdout and out.read_bytes() == b"prior destination", result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", type=Path)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--named-extents", dest="test", action="store_const", const=named_extents)
    modes.add_argument("--released-name", dest="test", action="store_const", const=released_name)
    modes.add_argument("--versioned-removal", dest="test", action="store_const", const=versioned_removal)
    parser.set_defaults(test=check)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        args.test(args.command.resolve(), Path(tmp))
