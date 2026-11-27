"""Verify the selected refusal and optionally compare two research writers on aliased LOADs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import ctypes
import os
import struct
import subprocess

import first_runpath as pkg
from soname import READERS, sections

PAGE, BASE, INDEX = 4096, 0x500000, 65
REQUEST = "$ORIGIN/p:" + "x" * 110


def aliased(staged, out, width):
    raw = bytearray(staged.read_bytes())
    ph, sh = READERS["rows"](raw)
    _, field, observer = sections(raw, sh)[b".observer"]
    assert observer[2] == 2 and observer[5] == 1
    # Keep LOAD order ascending; reuse GNU_EH_FRAME and GNU_STACK for the two aliases.
    frame, stack = (next(at for at, p in ph if p[0] == kind) for kind in (0x6474e550, 0x6474e551))
    last, original = ph[-1]
    assert original[0] == 1 and original[2] + original[5] == len(raw)
    assert frame < stack < last
    trailer = (len(raw) + PAGE - 1) // PAGE * PAGE
    assert trailer > len(raw)
    raw.append(23)  # The historical zero-tail placement requires this unclaimed byte to be zero.
    raw.extend(bytes(trailer + 301 - len(raw)))
    struct.pack_into("<II6Q", raw, frame, *original)
    for at, backing, size in [(stack, trailer, 301), (last, 0, width)]:
        struct.pack_into("<II6Q", raw, at, 1, 4, backing, BASE, BASE, size, size, PAGE)
    struct.pack_into("<QQ", raw, field + 16, BASE + INDEX, trailer + INDEX)
    out.write_bytes(raw)
    out.chmod(0o755)


def readings(file):
    raw = file.read_bytes()
    ph, sh = READERS["rows"](raw)
    named = sections(raw, sh)
    _, _, observer = named[b".observer"]
    assert (observer[2], observer[3], observer[5]) == (2, BASE + INDEX, 1)
    _, _, pool = named[b".dynstr"]
    assert pool[3] == pkg.tags(file)[1]
    assert any(p[0] == 1 and 0 <= pool[3] - p[3] <= p[5] - pool[5]
               and pool[3] - p[3] == pool[4] - p[2] for _, p in ph)
    # Both aliases are aligned, read-only, file-backed, with no BSS. Linux rounds each to a page.
    aliases = [p for _, p in ph if p[0] == 1 and p[3] == BASE]
    assert len(aliases) == 2
    declared = observer[4]
    for p in aliases:
        assert p[1] == 4 and p[2] % PAGE == 0 and 0 < p[5] == p[6] <= PAGE
    assert declared == aliases[0][2] + INDEX
    effective = aliases[-1][2] + INDEX
    assert effective != declared
    return raw[declared], raw[effective]


def check(work, args):
    zlib = ctypes.CDLL(str(args.zlib))
    zlib.zlibVersion.restype = ctypes.c_char_p
    version = zlib.zlibVersion().decode()
    linked = pkg.build(work, args.zlib, PAGE, relro=True, observer=True)
    (work / "ld").symlink_to(pkg.run(args.upstream, "--print-interpreter", linked).stdout.decode().strip())
    # A long valid interpreter path forces the preparatory PHT move on this linked input.
    interpreter = str(work) + "/" * (895 - len(str(work)) - 2) + "ld"
    staged = work / "staged"
    pkg.run(args.broader, "--page-size", "4096", "--set-interpreter", interpreter, "--output", staged, linked)
    env = {**pkg.ENV, "LD_LIBRARY_PATH": str(work)}
    for width in (1, 300):
        source = work / f"width-{width}"
        aliased(staged, source, width)
        assert readings(source) == (0, 0)
        pkg.execute(source, work / pkg.OLD, args.zlib, version, env=env)
        refused = work / "refused"
        before = subprocess.run([args.before, "--set-rpath", REQUEST, "--output", refused, source],
                                capture_output=True, env=pkg.ENV)
        assert before.returncode == 1 and not refused.exists(), before
        if args.stale:
            stale = work / "stale"
            pkg.run(args.stale, "--set-rpath", REQUEST, "--output", stale, source)
            assert readings(stale) == (0, 95) and pkg.path(stale) == [REQUEST.encode()]
            pkg.execute(stale, work / pkg.OLD, args.zlib, version, status=95, env=env)
        if args.candidate:
            successors = [("candidate", args.candidate), ("upstream", args.upstream)]
            written = pkg.check(args.candidate, work, source, args.zlib, version, source.name, successors, REQUEST)
            assert readings(written) == (0, 0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", type=Path, default=pkg.COMMAND, help="selected editor expected to refuse")
    parser.add_argument("--candidate", "--tool", type=Path, help="research writer checking all effective origins")
    for option in ["broader", "upstream"]:
        parser.add_argument("--" + option, type=Path, required=True)
    parser.add_argument("--stale", type=Path, help="also run the historical single-origin candidate")
    parser.add_argument("--zlib", type=Path, default=pkg.ZLIB)
    assert os.uname().machine == "aarch64" and os.sysconf("SC_PAGE_SIZE") == PAGE
    with TemporaryDirectory(prefix="elf-resident-origins-") as tmp:
        check(Path(tmp), parser.parse_args())
