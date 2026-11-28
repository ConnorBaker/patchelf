"""Exercise the two original full-table objects at the ordinary compound entry."""
import argparse
from itertools import combinations
import struct
from pathlib import Path
from tempfile import TemporaryDirectory
import runpy
import subprocess

here = Path(__file__).resolve().parent
fixtures = here.parents[3] / "tests/no-rpath-prebuild"
helpers = runpy.run_path(str(here / "interpreter-after-pool.py"))
interp = "/lib/ld-linux-aarch64.so.1"
paths = ["/foo:/bar:/xxxxxxxxxxxxxxx", "/foo:" + interp]


def intersecting_rows(file):
    """All ordinal pairs with a common file byte in these ordinary ELF32 sources."""
    data, width, order, offset, step, fmt, _ = helpers["sections"]["table"](file)
    assert (width, order, step) == (4, "<", 40)
    count, = struct.unpack_from("<H", data, 48)
    assert count
    occupied = []
    for i in range(count):
        row = struct.unpack_from(fmt, data, offset+i*step)
        if row[1] not in (0, 8):
            occupied.append((i, row[4], row[4]+row[5]))
    return [(i, j) for (i, begin, end), (j, other, stop) in combinations(occupied, 2)
            if max(begin, other) < min(end, stop)]


def replay(native, kit, directory):
    for arch, widths in [("mipsel", [8975, 8953]), ("i386", [8916, 8894])]:
        original = fixtures / ("no-rpath-" + arch)
        src = directory / ("full-" + arch)
        pool = helpers["sections"]["table"](original)[-1][".dynstr"][1]
        helpers["declared_object"](original, src, pool[3] - 0x400000, pool[5])
        assert not intersecting_rows(src)
        if kit:
            root = directory / arch
            (root / "lib").mkdir(parents=True)
            (root / "foo").mkdir()
            loader = "ld.so.1" if arch == "mipsel" else "ld-linux.so.2"
            (root / interp[1:]).symlink_to(kit / arch / loader)
            (root / "foo/libc.so.6").symlink_to(kit / arch / "libc.so.6")
        for i, (path, length) in enumerate(zip(paths, widths)):
            out = directory / f"{arch}-{i}"
            subprocess.run([native, "--page-size", "4096", "--set-interpreter", interp,
                            "--set-rpath", path, "--output", out, src], check=True)
            assert out.stat().st_size == length
            _, _, _, table, stride, _, named = helpers["sections"]["table"](out)
            a, _ = named[".interp"]
            b, pool_row = named[".dynstr"]
            pair = tuple(sorted((a, b)))
            assert intersecting_rows(out) == ([pair] if i == 1 else [])
            if i == 1:
                cell = table+a*stride
                for kind, pos, size in [(1, pool_row[4]+1, 0), (8, pool_row[4]+1, 15),
                                        (0, pool_row[4]+1, 15), (1, pool_row[4]+pool_row[5]-1, 1)]:
                    raw = bytearray(out.read_bytes())
                    struct.pack_into("<I", raw, cell+4, kind)
                    struct.pack_into("<II", raw, cell+16, pos, size)
                    control = directory/"section-control"
                    control.write_bytes(raw)
                    assert bool(intersecting_rows(control)) == (kind == 1 and size > 0)
            assert out.read_bytes()[pool[4]:pool[4]+pool[5]] == src.read_bytes()[pool[4]:pool[4]+pool[5]]
            query = subprocess.check_output([native, "--print-interpreter", "--print-rpath", "--print-needed", out])
            assert query.decode().splitlines() == [interp, path, "libc.so.6"]
            if kit:
                out.chmod(0o755)
                for binding in [[], ["-E", "LD_BIND_NOW=1"]]:
                    assert subprocess.check_output([kit/"qemu"/("qemu-"+arch), "-L", root, *binding, out]).strip() == b"Hello world"
            print(arch, path, length)
    word = directory / "original-filesz"
    helpers["declared_object"](fixtures/"no-rpath-mipsel", word, 100, 4)
    for src, path in [(word, paths[0]), (directory/"full-mipsel", "6")]:
        dest = directory/"refused"
        refused = subprocess.run([native, "--set-interpreter", interp, "--set-rpath", path,
                                  "--output", dest, src], capture_output=True)
        assert refused.returncode == 1 and not dest.exists()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("native", type=Path)
    p.add_argument("--kit", type=Path, help="qemu/, mipsel/ and i386/ tool directories")
    args = p.parse_args()
    with TemporaryDirectory() as work:
        replay(args.native.resolve(), args.kit.resolve() if args.kit else None, Path(work))
