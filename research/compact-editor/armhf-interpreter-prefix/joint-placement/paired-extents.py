"""Check the ordinary joint constructor on declared original O32 size-word readers."""
import argparse
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
table = runpy.run_path(str(HERE / "symbol-relocations.py"))["table"]
reading = runpy.run_path(str(HERE / "section-symbols.py"))["reading"]
INTERP = b"/lib/ld-linux-aarch64.so.1"
RUNPATH = b"/foo:/bar:/xxxxxxxxxxxxxxx"


def programs(data, endian):
    at = struct.unpack_from(endian + "I", data, 28)[0]
    stride, count = struct.unpack_from(endian + "HH", data, 42)
    return at, [(p, struct.unpack_from(endian + "8I", data, p)) for p in range(at, at+stride*count, stride)]


def mapped(data, rows, page, address, size):
    owner = next(r for _, r in reversed(rows) if r[0] == 1 and r[5] and
                 r[2]//page <= address//page <= (r[2]+r[5]-1)//page)
    assert owner[4] == owner[5] or address+size <= owner[2]+owner[4]
    offset = owner[1]//page*page + address - owner[2]//page*page
    return owner[6], data[offset:offset+size]


def check(native, previous, work, arch):
    src = ROOT / "tests/no-rpath-prebuild" / ("no-rpath-" + arch)
    data, width, endian, _, _, _, sections = table(src)
    assert width == 4
    pht, rows = programs(data, endian)
    (base, ph), = [(p, r) for p, r in rows if r[0] == 3]
    symbols, names = (sections[s][1] for s in (".symtab", ".strtab"))
    files = [p for p in range(symbols[4], symbols[4]+symbols[5], symbols[9]) if data[p+12] == 4]
    pool = data[names[4]:names[4]+names[5]]
    def compilation_file(pos):
        index = struct.unpack_from(endian+"I", data, pos)[0]
        return pool[index:pool.index(b"\0", index)]
    files.sort(key=lambda i: compilation_file(i) != b"no-rpath.c")
    assert len(files) >= 2
    low, high = (base+16, base+17) if endian == "<" else (base+19, base+18)
    mem_low = base+20 if endian == "<" else base+23
    cases = [
        ("stock", [], INTERP, 27, False),
        ("adjacent-high", [(high, 1)], INTERP, 27, False),
        ("low", [(low, 1)], INTERP, 525, False),
        ("separate-size-words", [(low, 1), (mem_low, 1)], INTERP, 525, False),
        ("straddling-size-words", [(base+19, 2)], INTERP, 27 if endian == "<" else 525, False),
        ("memory-word", [(base+20, 4)], INTERP, 27, False),
        ("file-word", [(base+16, 4)], INTERP, 27, True),
        ("fitting-word", [(base+16, 4)], data[ph[1]:ph[1]+ph[4]-1], 13, False),
        ("both-words", [(base+16, 4), (28, 4)], INTERP, None, False),
    ]
    oldpool = sections[".dynstr"][1]
    for label, observed, path, nominal, moved in cases:
        source = work / (arch+"-"+label)
        dest = source.with_suffix(".out")
        original = bytearray(data)
        for sym, (off, size) in zip(files, observed, strict=False):
            struct.pack_into(endian+"IIBBH", original, sym+4, 0x400000+off, size, 1, 0, 0xfff1)
        source.write_bytes(original)
        dest.write_bytes(b"original destination")
        result = subprocess.run([native, "--page-size", "4096", "--set-rpath", RUNPATH,
                                 "--set-interpreter", path, "--output", dest, source], capture_output=True)
        if nominal is None:
            assert result.returncode == 1 and dest.read_bytes() == b"original destination", (source, result)
            continue
        assert result.returncode == 0, (source, result.stderr)
        new, _, _, _, _, _, fresh = table(dest)
        newpht, newrows = programs(new, endian)
        (_, final), = [(p, r) for p, r in newrows if r[0] == 3]
        assert (newpht != pht) == moved and len(newrows) == len(rows)
        assert final[4:6] == (nominal, ph[5])
        assert new[final[1]+nominal-1] == 0
        secva, symbols_at, named, _ = reading(dest)
        assert (secva, symbols_at, named) == (final[2], [final[2]], path+b"\0")
        dynstr = fresh[".dynstr"][1]
        assert new[dynstr[4]:dynstr[4]+dynstr[5]] == data[oldpool[4]:oldpool[4]+oldpool[5]] + RUNPATH + b"\0"
        for (_, row), (_, after) in zip(rows, newrows, strict=True):
            if row[0] == 1 and row[1] == 0:
                assert after[1]+after[4] == final[1]+len(path)+1
        for page in (4096, 8192, 16384, 32768, 65536):
            assert mapped(new, newrows, page, final[2], len(path)+1)[1] == path+b"\0"
            for off, size in observed:
                assert mapped(original, rows, page, 0x400000+off, size) == mapped(new, newrows, page, 0x400000+off, size)
        print(arch, label, "file", len(new), "p_filesz", nominal, "p_memsz", final[5], "PHT", newpht)

    # One existing page world cannot originally read this new PT_NOTE at its VA.
    # An EOF extension can enroll the original note even when every old payload byte survives.
    phantom = bytearray(data)
    null, = [p for p, ph in rows if ph[0] == 0]
    addr = 0x400000 + len(data) + oldpool[5] + len(RUNPATH) + 1
    struct.pack_into(endian+"8I", phantom, null, 4, 0x164, addr, addr, 4, 4, 4, 4)
    source, out = work / (arch+"-absent-note"), work / (arch+"-absent-note.out")
    source.write_bytes(phantom)
    _, before = programs(phantom, endian)
    assert not any(r[0] == 1 and r[5] and r[2]//4096 <= addr//4096 <= (r[2]+r[5]-1)//4096 for _, r in before)
    for tool, accepted in [(native, False)] + ([(previous, True)] if previous else []):
        out.write_bytes(b"held destination")
        result = subprocess.run([tool, "--page-size", "4096", "--set-interpreter", INTERP, "--set-rpath", RUNPATH,
                                 "--output", out, source], capture_output=True)
        assert result.returncode == (0 if accepted else 1), (arch, tool, result.stderr)
        if accepted:
            changed = out.read_bytes()
            _, fresh = programs(changed, endian)
            assert mapped(changed, fresh, 4096, addr, 4)[1] == INTERP[:4]
        else:
            assert out.read_bytes() == b"held destination"


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("native", type=Path)
    cli.add_argument("--previous", type=Path, help="ordinary native built with the previous 9b7b1f6682 constructor")
    args = cli.parse_args()
    with TemporaryDirectory(prefix="patchelf-pair-extents-") as tmp:
        for arch in ("mips", "mipsel"):
            check(args.native.resolve(), args.previous.resolve() if args.previous else None, Path(tmp), arch)
