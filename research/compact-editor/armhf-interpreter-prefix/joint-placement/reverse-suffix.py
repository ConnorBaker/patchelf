"""Test two original DT_STRSZ byte subscribers with a private MIPSel provider."""
import argparse
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
prior = runpy.run_path(str(here / "copied-pool-guest.py"))
roles = prior["roles"]
path = "/foo"
interp = "/" + "u"*250 + path


def original(work, byte, declared):
    raw = work / "main-byte"
    prior["guest"](raw, 0x1f4 + byte)
    dest = work / (("declared" if declared else "unmarked") + str(byte))
    roles["inputs"]["declared_object"](raw, dest, 936, 133)
    data = bytearray(dest.read_bytes())
    assert struct.unpack_from("<II", data, 0x1f0) == (10, 133)
    if declared:
        _, _, _, _, _, _, secs = roles["inputs"]["sections"]["table"](dest)
        syms, strings = (secs[s][1] for s in (".symtab", ".strtab"))
        cell = syms[4] + 41 * syms[9]
        key, _, _, typ, _, _ = struct.unpack_from("<IIIBBH", data, cell)
        assert typ == 4 and data[strings[4]+key:].split(b"\0", 1)[0] == b"crtstuff.c"
        struct.pack_into("<IIBBH", data, cell+4, 0x4001f4+byte, 1, 1, 0, 0xfff1)
        dest.write_bytes(data)
    return dest


def conflicts(file):
    _, rows = roles["roles"]["headings"](file.read_bytes())
    areas = [(i, start, start+size) for i, row in enumerate(rows)
             for typ, start, size in [struct.unpack_from("<I8xII", row, 4)]
             if typ not in (0, 8) and size]
    return [(x[0], y[0], max(x[1], y[1]), min(x[2], y[2])) for x, y in combinations(areas, 2)
            if max(x[1], y[1]) < min(x[2], y[2])]


def check(work, lean, union, cpp, kit, broader):
    run, env = roles["build_readers"](work, lean)
    root = work / "root"
    private = root / "foo"
    private.mkdir(parents=True)
    loader = root / interp.lstrip("/")
    loader.parent.mkdir()
    (root / "lib").mkdir()
    for f in (loader, root / "lib/ld.so.1"):
        f.symlink_to(kit / "ld.so.1")
    (private / "libc.so.6").symlink_to(kit / "libc.so.6")

    def guest(file, expected, original_path=False):
        file.chmod(0o755)
        search = ["-E", "LD_LIBRARY_PATH=/foo"] if original_path else []
        for mode in ([], ["-E", "LD_BIND_NOW=1"]):
            p = subprocess.run([kit / "qemu-mipsel", "-L", root, "-U", "LD_LIBRARY_PATH",
                                "-U", "LD_BIND_NOW", *search, *mode, file], capture_output=True, timeout=15)
            assert p.returncode == expected, (file, p)
            assert ((b"Invalid PT_INTERP entry" in p.stderr) if expected == 255
                    else (b"error while loading shared libraries" in p.stderr) if expected == 127
                    else p.stderr == b""), p

    def apply(tool, src, target, dst, success):
        sentinel = b"preserve on refusal"
        dst.write_bytes(sentinel)
        argv = [tool, "--set-rpath", target, "--set-interpreter", interp, "--output", dst, src]
        p = subprocess.run(argv, capture_output=True, timeout=60)
        assert (p.returncode == 0) == success, (p, src)
        if not success:
            assert dst.read_bytes() == sentinel

    for byte, label, before, after in [(0, "low", 133, 138), (1, "high", 0, 0)]:
        src = original(work, byte, True)
        control = original(work, byte, False)
        assert not conflicts(src) and not conflicts(control)
        guest(src, before, True)
        for tool in [union, *broader]:
            out = work / "control"
            apply(tool, control, path, out, True)
            guest(out, after)
            apply(tool, src, path, work / (label+".direct"), byte == 1)
            if byte:
                guest(work / "high.direct", 0)
        # Use the exact union executable for the remaining directory and size checks.
        apply(union, src, path, work / (label+".direct"), byte == 1)
        apply(union, src, interp, work / (label+".equal"), byte == 0)
    low = work / "declared0"
    basis = work / "padded-basis"
    apply(union, low, "/" + "w"*250 + path, basis, True)
    driver = [lean, "-DwarningAsError=true", "--run", here / "ReverseSuffix.lean"]
    shared, padded, high = (work / s for s in ("shared", "separate", "high.direct"))
    run(*driver, "shared", low, work / "low.equal", shared, path, interp, env=env)
    run(*driver, "separate", low, basis, padded, path, interp, env=env)
    run(*driver, "check", work / "declared1", high, "-", path, interp, env=env)
    assert conflicts(shared) == [(1, 8, 8335, 8591)] and not conflicts(padded) and not conflicts(high)
    for f, size, width, idx, exit_code in [(shared, 9177, 389, 384, 133), (padded, 9433, 389, 384, 133),
                                          (high, 9182, 138, 133, 0)]:
        b = f.read_bytes()
        assert len(b) == size and b[936:1069] == low.read_bytes()[936:1069]
        assert struct.unpack_from("<I", b, 0x1f4) == (width,) and struct.unpack_from("<I", b, 652) == (idx,)
        guest(f, exit_code)
        print(f.name, size, width, idx, exit_code, sha256(b).hexdigest())

    for f in (low, work / "declared1", shared, padded, high):
        unchanged = f in (low, work / "declared1")
        for new in ("libX.so.6", "libc-priv.so.6"):
            for flags in ([], ["--no-clobber-old-sections"]):
                renamed = work / "renamed"
                run(cpp, *flags, "--replace-needed", "libc.so.6", new, "--output", renamed, f)
                printed = subprocess.check_output([cpp, "--print-interpreter", "--print-rpath", "--print-needed",
                                                   renamed]).splitlines()
                broken = f == shared and not flags
                want = b"Z"*255 if broken else b"/lib/ld.so.1" if unchanged else interp.encode()
                assert printed == [want, b"" if unchanged else path.encode(), new.encode()]
                provider = private / new
                provider.symlink_to(kit / "libc.so.6")
                guest(renamed, 255 if broken else 8 if f == high and new == "libX.so.6" else 0, unchanged)
                provider.unlink()
                guest(renamed, 255 if broken else 127, unchanged)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default="lean")
    for k in ("union", "upstream", "mipsel-runtime"):
        ap.add_argument("--"+k, required=True, type=Path)
    ap.add_argument("--broader", action="append", default=[], type=Path)
    args = ap.parse_args()
    with TemporaryDirectory(prefix="patchelf-suffix-") as tmp:
        check(Path(tmp), args.lean, args.union.resolve(), args.upstream.resolve(), args.mipsel_runtime.resolve(),
              [f.resolve() for f in args.broader])
