"""Compare a directory-directory alias with adjacent tables on a linked zlib package.

Run with widths-before.so from independent-extents.py, the independent SET executable,
the Nix-patched loader, and its libc directory. Use matching IndependentPath and
IntervalAssignments oleans on LEAN_PATH. The original 124-byte nominal and 20-byte
residual mapped readings are unchanged by placing SHN_UNDEF over the end of PT_NULL.
"""
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
extent = runpy.run_path(str(HERE / "independent-extents.py"))


def place(src, overlap):
    raw = bytearray(src)
    ph, sh = struct.unpack_from("<QQ", raw, 32)
    pe, pn, se, sn = struct.unpack_from("<HHHH", raw, 54)
    assert raw[4:6] == bytes([2, 1]) and (pe, se) == (56, 64)
    raw.extend(bytes(-len(raw) % 8))
    newph = len(raw)
    programs = raw[ph:ph+pn*pe] + bytes(pe)  # append a PT_NULL row
    sections = raw[sh:sh+sn*se]
    assert sections[:overlap] == programs[len(programs)-overlap:]
    newsh = newph + len(programs) - overlap
    loads = [(r[2], i) for i in range(pn)
             if (r := struct.unpack_from("<II6Q", programs, i*pe))[0] == 1]
    pos, last = max(loads)
    length = newsh + len(sections) - pos
    struct.pack_into("<QQ", programs, last*pe+32, length, length)
    struct.pack_into("<QQ", raw, 32, newph, newsh)
    struct.pack_into("<H", raw, 56, pn+1)
    return raw + programs[:len(programs)-overlap] + sections


def replay(cached, candidate, link, libc, work):
    lib = extent["shared"]["lib"]
    (work/"z").mkdir()
    shutil.copy2(lib, work/"z/libz.so.1")
    argv = [link, "--library-path", libc, cached.parent/"call"]
    for n in (0, 8, 48):
        src, target, emitted = (work/(f"{n}-{s}.so") for s in ("source", "target", "argv"))
        src.write_bytes(place(cached.read_bytes(), n))
        subprocess.run(["lean", "--run", HERE/"DirectoryAliasPathCheck.lean", src, target,
                        "overlap" if n else "apart"], check=True)
        r = subprocess.run([candidate, "--set-rpath", "$ORIGIN/z", "--output", emitted, src], capture_output=True)
        assert (r.returncode == 0) == (n == 0) and emitted.exists() == (n == 0)
        if not n:
            assert emitted.read_bytes() == target.read_bytes()
        call = extent["loader"]["call"]
        assert call(argv, src)[:2] == (b"1.3.1", extent["loader"]["alternate"])
        assert call(argv, target) == (b"1.3.2", work/"z/libz.so.1", [])
        assert subprocess.check_output([candidate, "--print-rpath", target]) == b"$ORIGIN/z\n"
    (work/"z").rename(work/"withdrawn")
    for output in work.glob("*-target.so"):
        r = subprocess.run([*argv, output], env={}, capture_output=True)
        assert r.returncode or r.stdout.split()[1] != os.fsencode(work/"z/libz.so.1")


def section_zero(before, after, pinned, work):
    """Exercise --section-zero widths-before.so widths-after.so PINNED with SectionZeroCheck imports built."""
    for src, out in extent["directory_aliases"](before, after, work):
        if src.stem == "apart":
            continue
        bad = src.stem == "conflict"
        for file, corrupt in [(src, bad), (out, False)]:
            listing = subprocess.check_output(["readelf", "-SW", file])
            row0, = [line for line in listing.splitlines() if b"[ 0]" in line]
            assert (b"<corrupt>" in row0) == corrupt
            assert subprocess.check_output([pinned, "--print-rpath", file]).strip()
            grow = subprocess.run([pinned, "--set-rpath", "Q"*400, "--output", work/"grown.so", file],
                                  capture_output=True)
            assert (grow.returncode != 0) == corrupt
            if corrupt:
                assert b"section name offset out of bounds" in grow.stderr
        # Another actual SHT can fetch its first searched spelling from the same physical word.
        raw = bytearray(src.read_bytes())
        sh, = struct.unpack_from("<Q", raw, 40)
        stride, _, strings = struct.unpack_from("<HHH", raw, 58)
        struct.pack_into("<Q", raw, sh+strings*stride+24, sh)
        struct.pack_into("<I", raw, sh+stride, 3)
        (work/("strings-"+src.name)).write_bytes(raw)
    # The gABI string table may also contain a string no section references.
    raw = bytearray((work/"agrees.so").read_bytes())
    sh, = struct.unpack_from("<Q", raw, 40)
    stride, _, strings = struct.unpack_from("<HHH", raw, 58)
    pool_header = sh+strings*stride+24
    pos, size = struct.unpack_from("<QQ", raw, pool_header)
    pool = raw[pos:pos+size]
    struct.pack_into("<QQ", raw, pool_header, len(raw), size+2)
    for byte in [b"A", b"B"]:
        (work/(byte.decode()+".so")).write_bytes(raw+pool+byte+b"\0")
    subprocess.run(["lean", "--run", HERE/"SectionZeroCheck.lean", work], check=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-directory-overlap-") as directory:
        run, args = (section_zero, sys.argv[2:]) if sys.argv[1:2] == ["--section-zero"] else (replay, sys.argv[1:])
        run(*(Path(arg).resolve() for arg in args), Path(directory))
