"""Run the ARMhf guest that reads the low e_phoff byte through a local absolute object.

Supply qemu-arm and an ARMhf sysroot with libc.so.6 and both PT_INTERP aliases.
The optional old and candidate executables are exercised through ordinary SET argv.
The three layouts are constructed directly from the pinned upstream fixture.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import struct
import subprocess
import tempfile

from Replay import FIXTURE, ROUTE, original


def word(buf, pos):
    return struct.unpack_from("<I", buf, pos)[0]


def put(buf, pos, value):
    struct.pack_into("<I", buf, pos, value)


def layout(source, pad):
    """Independent ELF32LE layout oracle for the exact SHA-bound upstream file."""
    buf = bytearray(source)
    interpreter, runpath = (ROUTE[i].encode() + b"\0" for i in (3, 5))
    sht = word(buf, 32)
    buf[308:308 + len(interpreter)] = interpreter
    for cell in (sht + 40 + 20, 52 + 2 * 32 + 16, 52 + 2 * 32 + 20):
        put(buf, cell, len(interpreter))

    load = 65536
    start = load + pad
    pool = buf[568:633] + runpath
    pool_off = start + 9 * 32
    pool_va = 0x8000 + pool_off
    size = pool_off + len(pool) - load
    table = buf[52:308]
    for field, value in enumerate([start, 0x8000 + start, 0x8000 + start, 288, 288], start=1):
        put(table, 32 + field * 4, value)
    table += struct.pack("<8I", 1, load, 0x18000, 0x18000, size, size, 4, 4096)
    put(buf, 28, start)
    struct.pack_into("<H", buf, 44, 9)
    struct.pack_into("<3I", buf, sht + 7 * 40 + 12, pool_va, pool_off, len(pool))
    dyn = stop = 1060
    while tag := word(buf, stop):
        if tag in (5, 10):
            put(buf, stop + 4, pool_va if tag == 5 else len(pool))
        stop += 8
    buf[dyn:stop + 16] = struct.pack("<II", 29, 65) + buf[dyn:stop + 8]
    return buf + bytes(start - len(buf)) + table + pool


def watch(source):
    buf = bytearray(source)
    # Local STT_OBJECT, size 1, SHN_ABS. main's Thumb ldr/ldrb/bx reads that virtual address.
    struct.pack_into("<II", buf, 6136 + 4, 0x801c, 1)
    struct.pack_into("<H", buf, 6136 + 14, 0xfff1)
    struct.pack_into("<4HI", buf, 800, 0x4801, 0x7800, 0x4770, 0xbf00, 0x801c)
    return buf


def replay(args, work):
    src = original(FIXTURE)
    assert sha256(src).hexdigest() == "9b0d968d8817de7f6cee8c541483edd42ff07ab58ee74b54a388a656a4c2d51c"
    assert sha256(layout(src, 0)).hexdigest() == "d815cfe18f740254ac7ff62c90e5ff9381a6ddb695d8a94118b4703eb6841f4d"
    watched = watch(src)
    cases = [
        ("original", watched, 52, 8, 52, "b9587c7825ee46e580113e4864fda8fe37337e982a856214be8261dd43f35e9a"),
        ("zero", layout(watched, 0), 65536, 9, 0, "730b1c802d80f038fd4b34812ac9a26008527c9cb67b36fb3d66b386c70de910"),
        ("padded", layout(watched, 52), 65588, 9, 52, "2996b07363767e4442818710136677b80f3cc2cbd5f61aa083c971fffd8517e3"),
    ]
    for label, buf, start, count, status, digest in cases:
        assert sha256(buf).hexdigest() == digest
        assert word(buf, 28) == start and struct.unpack_from("<H", buf, 44)[0] == count
        rows = list(struct.iter_unpack("<8I", buf[start:start + 32 * count]))
        phdr, = (r for r in rows if r[0] == 6)
        assert phdr == (6, start, 0x8000 + start, 0x8000 + start, 32*count, 32*count, 5, 4)
        if count == 9:
            size = start + 288 + 92 - 65536
            assert rows[-1] == (1, 65536, 98304, 98304, size, size, 4, 4096)
        exe = work / label
        exe.write_bytes(buf)
        exe.chmod(0o755)
        proc = subprocess.run([args.qemu, "-L", args.guest, exe], capture_output=True)
        assert (proc.returncode, proc.stdout, proc.stderr) == (status, b"", b""), proc
        print(label, digest, f"e_phoff={start} phnum={count} guest={status}")
    for editor, accepts in ((args.incumbent, False), (args.candidate, True)):
        if editor:
            out = work / "issued"
            out.write_bytes(b"sentinel")
            proc = subprocess.run([editor, *ROUTE, "--output", out, work/"original"], capture_output=True)
            if accepts:
                assert (proc.returncode, proc.stdout, proc.stderr) == (0, b"", b""), proc
                assert out.read_bytes() == (work/"padded").read_bytes()
            else:
                assert proc.returncode == 1 and proc.stderr == b"patchelf: pool placement changes observed storage\n", proc
                assert out.read_bytes() == b"sentinel"
            for opt, expected in (("--print-interpreter", ROUTE[3]), ("--print-rpath", ROUTE[5]), ("--print-needed", "libc.so.6")):
                assert subprocess.check_output([editor, opt, work/"padded"]) == (expected + "\n").encode()
            print("editor", sha256(Path(editor).read_bytes()).hexdigest(), f"accepted={accepts}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("qemu", type=Path)
    ap.add_argument("guest", type=Path)
    ap.add_argument("--incumbent", type=Path, help="original layout from the f85aacb3 native receipt")
    ap.add_argument("--candidate", type=Path, help="candidate using observed e_phoff bytes for placement")
    with tempfile.TemporaryDirectory(prefix="armhf-placement-") as t:
        replay(ap.parse_args(), Path(t))
