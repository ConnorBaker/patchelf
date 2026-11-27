"""Read an original section-header word in a running O32 program across two independent edits."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import re
import resource
import struct

from replay import run


def watched(original, work, arch, order, table="labels"):
    b = bytearray(original.read_bytes())
    word, half = struct.Struct(order + "I"), struct.Struct(order + "H")
    read = lambda p: word.unpack_from(b, p)[0]
    short = lambda p: half.unpack_from(b, p)[0]
    sht, stride = read(32), short(46)
    row = sht + (short(50) if table == "labels" else short(48)-1)*stride
    rx = read(28) + 3*short(42)
    assert (read(rx), read(rx+4), read(rx+24)) == (1, 0, 5)
    # Extend the original RX LOAD just far enough to include the observed section row.
    for field in [16, 20]:
        word.pack_into(b, rx+field, row+stride)
    symtab, = [s for s in range(sht, sht+stride*short(48), stride) if read(s+4) == 2]
    sym = read(symtab+16) + 74*read(symtab+36)
    assert short(sym+14) == 0xfff1  # SHN_ABS in upstream’s .symtab.
    for name, off in [("offset", row+16), ("size", row+20)]:
        va = read(rx+8) + off
        assert 0 < off < 0x8000 and va >> 16 == 0x40
        # main reads *va, then returns its low byte.
        for i, op in enumerate([0x3c080040, 0x8d020000+off, 0, 0x03e00008, 0x304200ff]):
            word.pack_into(b, 0x510+4*i, op)
        word.pack_into(b, sym+4, va)
        word.pack_into(b, sym+8, 4)
        for typed in [True, False]:
            b[sym+12] = 0x11 if typed else 0x10  # STT_OBJECT or STT_NOTYPE
            src = work / f"{arch}-{table}-{name}-{typed}"
            src.write_bytes(b)
            src.chmod(0o755)
            yield src, name, typed, read(off) % 256


def append_last(prior, dest, order):
    """Another representative for the same C++ successor requirement on these sources."""
    data = bytearray(prior.read_bytes())
    read = lambda pos: struct.unpack_from(order+"I", data, pos)[0]
    short = lambda pos: struct.unpack_from(order+"H", data, pos)[0]
    tabs = [read(32)+i*short(46) for i in range(1, short(48))]
    rows = [p for p in tabs if read(p+4) == 3 and read(p+8) & 2 == 0 and read(p+20) > 0]
    last = max(rows, key=lambda p: read(p+16))
    offset, length = read(last+16), read(last+20)
    assert read(last+32) == 1 and offset+length <= len(data)
    struct.pack_into(order+"I", data, last+16, len(data))
    data.extend(data[offset:offset+length])
    dest.write_bytes(data)
    dest.chmod(0o755)


def check(args, arch, order, work):
    stock = Path(__file__).resolve().parents[3] / "tests/no-rpath-prebuild" / ("no-rpath-"+arch)
    guest = getattr(args, arch+"_root")
    base = [args.qemu_dir/("qemu-"+arch), "-L", guest]
    providers = work / (arch+"-providers")
    providers.mkdir()
    alias = providers/"libother.so.6"
    alias.symlink_to((guest/"lib/libc.so.6").resolve())

    def execute(file, expected, provider=False):
        search = ["-E", "LD_LIBRARY_PATH="+str(providers)] if provider else []
        for mode in [[], ["-E", "LD_BIND_NOW=1"]]:
            run(*base, *search, *mode, file, rc=expected)

    def next_edit(file, output, reject=False):
        _, err = run(args.upstream, "--replace-needed", "libc.so.6", alias.name,
                     "--output", output, file, rc=-6 if reject else 0)
        if reject:
            assert b"lastReplaced + 1 < shdrs.size()" in err
        else:
            assert alias.name.encode() in run("readelf", "-Wd", output)[0]

    inputs = [(stock, "stock", False, 0), *watched(stock, work, arch, order)]
    for source, field, typed, initial in inputs:
        mid, out = work/"set", work/"next"
        execute(source, initial)
        run(args.previous, "--set-rpath", "$ORIGIN/z", "--output", mid, source)
        execute(mid, initial)
        next_edit(mid, out, reject=True)
        if arch == "mipsel" and field == "size" and typed:
            another = work/"terminal-static-strings"
            append_last(mid, another, order)
            execute(another, 143)
            next_edit(another, out)
            execute(out, 143, provider=True)
            execute(out, 127)
        if field == "offset" and typed:
            mid.write_bytes(b"previous publication")
            run(args.editor, "--set-rpath", "$ORIGIN/z", "--output", mid, source, rc=1)
            assert mid.read_bytes() == b"previous publication"
            continue
        run(args.editor, "--set-rpath", "$ORIGIN/z", "--output", mid, source)
        now = (149 if arch == "mips" else 153) if field == "offset" else initial
        execute(mid, now)
        if field == "stock" or (field == "size" and typed):
            for f in [source, mid]:
                next_edit(f, out)
                if arch == "mips":
                    execute(out, 255, provider=True)  # Same mapping failure on the untouched upstream source.
                else:
                    if field == "size":
                        sections = run("readelf", "-SW", out)[0]
                        row = re.search(rb"^\s*\[40\] (\S+).*?\s(00018f|000560)\s", sections, re.M)
                        expected = (b".symtab", b"000560") if f == mid else (b".shstrtab", b"00018f")
                        assert row and row.groups() == expected
                    code = 96 if f == mid and field == "size" else initial
                    execute(out, code, provider=True)
                    execute(out, 127)
    if args.terminal:
        for table in ["labels", "last"]:
            for src, field, typed, initial in watched(stock, work, arch, order, table):
                execute(src, initial)
                changes = table == "last" and field == "offset"
                mid, out = work/"terminal", work/"next"
                if changes and typed:
                    mid.write_bytes(b"previous publication")
                    run(args.terminal, "--set-rpath", "$ORIGIN/z", "--output", mid, src, rc=1)
                    assert mid.read_bytes() == b"previous publication"
                    # The other layout pays for its label-row write on this very source.
                    run(args.editor, "--set-rpath", "$ORIGIN/z", "--output", out, src)
                    execute(out, initial)
                    if arch == "mipsel":
                        next_edit(out, mid)
                        execute(mid, 153, provider=True)
                    continue
                run(args.terminal, "--set-rpath", "$ORIGIN/z", "--output", mid, src)
                expected = (149 if arch == "mips" else 153) if changes else initial
                execute(mid, expected)
                next_edit(mid, out)
                execute(out, 255 if arch == "mips" else expected, provider=True)
                if arch == "mipsel":
                    execute(out, 127)
    print(arch, "original field checked through the first edit and the independent C++ edit")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ["editor", "previous", "upstream", "qemu-dir", "mips-root", "mipsel-root"]:
        p.add_argument("--"+key, type=Path, required=True)
    p.add_argument("--terminal", type=Path, help="also test the constructor electing the last original row")
    args = p.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with TemporaryDirectory(prefix="patchelf-o32-sections-") as tmp:
        for arch, order in [("mips", ">"), ("mipsel", "<")]:
            check(args, arch, order, Path(tmp))
