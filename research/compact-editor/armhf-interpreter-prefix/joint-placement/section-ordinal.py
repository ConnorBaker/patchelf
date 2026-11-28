"""Follow the original .interp symbol and a named raw byte through two directory assignments."""
import argparse
from pathlib import Path
import re
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
replay = runpy.run_path(str(here / "role-reading.py"))
roles = replay["roles"]


def word(data, off):
    return struct.unpack_from("<I", data, off)[0]


def permute(src):
    """Move the typed NOTE before the ABI NOTE and keep the interpreter at ordinal one."""
    start, rows = roles["headings"](src)
    target = {1: 2, 2: 3, 3: 43, 43: 1}
    assert len(rows) == 44 and sorted(target) == sorted(target.values())
    out = bytearray(src)
    for i, row in enumerate(rows):
        offset = start + 40*target.get(i, i)
        out[offset:offset+40] = row
        # This source has no sh_link, relocation sh_info or shstrndx in the cycle.
        assert word(row, 24) not in target
        if word(row, 4) in (4, 9):
            assert word(row, 28) not in target
        if word(row, 4) in (2, 11):
            pos, size = struct.unpack_from("<II", row, 16)
            for symbol in range(pos, pos+size, word(row, 36)):
                old, = struct.unpack_from("<H", src, symbol+14)
                struct.pack_into("<H", out, symbol+14, target.get(old, old))
    assert struct.unpack_from("<H", src, 50)[0] not in target
    return out


def check(work, lean, upstream):
    run, env = replay["build_readers"](work, lean)
    source = roles["source"]()
    start, rows = roles["headings"](source)
    sym = word(rows[41], 16) + word(rows[41], 36)
    assert sym == 6256 and word(rows[39], 20) == 0
    for name, byte in [("low", 0), ("high", 1)]:
        src = bytearray(source)
        struct.pack_into("<II", src, start+39*40+16, sym+14+byte, 1)
        (work/(name+".src")).write_bytes(src)
    checker = [lean, "-DwarningAsError=true", "--run", here/"SectionOrdinalCheck.lean"]
    run(*checker, "emit", env=env)
    for lane in ("low", "high"):
        def file(label):
            return work/(lane+"."+label)
        src = file("src").read_bytes()
        split = roles["transfer"](src, file("pair").read_bytes())
        pool = rows[40]
        pos = word(pool, 16)
        assert src[pos+2:pos+9] == b"symtab\0"  # Prior bounded election on this source.
        struct.pack_into("<I", split, roles["headings"](split)[0]+40, 2)
        file("split").write_bytes(split)
        file("permuted").write_bytes(permute(split))
        for label, ndx, after in [("src", 1, 1), ("pair", 1, 41), ("split", 43, 42), ("permuted", 1, 42)]:
            nxt = file(label+".next")
            run(upstream, "--replace-needed", "libc.so.6", "libc-priv.so.6", "--output", nxt, file(label))
            assert subprocess.check_output([upstream, "--print-needed", nxt]) == b"libc-priv.so.6\n"
            for rep, i in [(file(label), ndx), (nxt, after)]:
                syms = subprocess.check_output(["readelf", "-sW", rep], text=True)
                symbol = re.search(rf"^\s*1:\s+([\da-f]+)\s+0 SECTION LOCAL\s+DEFAULT\s+{i} \.interp$", syms, re.M)
                data = rep.read_bytes()
                assert symbol and int(symbol[1], 16) == word(roles["headings"](data)[1][i], 12)
                if rep == nxt:
                    assert data[sym+14] == 0    # The original file offset has another meaning now.
                dump = subprocess.check_output(["readelf", "-x", ".mdebug.abi32", rep], text=True)
                expect = i if lane == "low" else 0
                assert re.search(rf"^\s+0x\w+ {expect:02x}\s+", dump, re.M), (rep.name, dump)
            print(f"{lane} {label}: successive .interp ordinals {ndx}, {after}")
    run(*checker, "observe", env=env)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", default="lean")
    cli.add_argument("--upstream", type=Path, required=True, help="assertion-enabled pinned 2b4b49d36b")
    options = cli.parse_args()
    with TemporaryDirectory(prefix="elf-raw-ordinal-") as tmp:
        check(Path(tmp), options.lean, options.upstream.resolve())
