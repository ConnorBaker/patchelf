"""Compare one original GNU_STACK field across two actual libpng file edits."""
from hashlib import sha256
from pathlib import Path
import os
import runpy
import struct
import subprocess
import tempfile

root = Path(__file__).resolve().parents[4]
editor = root / "editor/.lake/build/bin/patchelf"
builder = Path("/nix/store/jbcx062jzh1gv5rjmbri2rcpc9gjrx3n-patchelf-0.19.2/bin/patchelf")
png = Path("/nix/store/6prhznz9mhn4021ag2wmx9vn8ssckin5-libpng-apng-1.6.59/lib/libpng16.so.16")
package = root / "research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix/cache-510192a2d"
env = {name: os.environ[name] for name in ("PATH", "HOME")}

def run(*args):
    return subprocess.run(args, check=True, capture_output=True, env=env).stdout

def digest(value):
    return sha256(value).hexdigest()

def stack(data):
    phoff, = struct.unpack_from("<Q", data, 32)
    width, count = struct.unpack_from("<HH", data, 54)
    assert data[:6] == b"\x7fELF\x02\x01" and width == 56
    field, = [i + 48 for i in range(phoff, phoff + width*count, width)
              if struct.unpack_from("<I", data, i)[0] == 0x6474e551]
    return field, struct.unpack_from("<Q", data, field)[0]

assert digest(editor.read_bytes()) == "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"
assert digest(builder.read_bytes()) == "23a72e96fbe9c923bd4832ad3dc3d2f5e7c9e63e9537ad28ca9c7f13aded488b"
with tempfile.TemporaryDirectory(prefix="patchelf-png-stack-alignment-") as temp:
    work = Path(temp)
    cached, source, shrunk, final = [work / name for name in ("cached.so", "source.so", "shrunk.so", "final.so")]
    run(builder, "--build-resolution-cache", "--output", cached, png)
    original = cached.read_bytes()
    assert digest(original) == "cc60f45325302c0ed0c44a917b5fedea896deafa23f7fc944b2f2238095236dd"
    at, old = stack(original)
    assert old == 16
    zlib, glibc = run(editor, "--print-rpath", cached).rstrip().decode().split(":")
    (work/"notes.h").write_text(runpy.run_path(str(root/"editor/tests/resolution_note.py"))["NOTES"])
    reader, pixel = work/"reader", work/"pixel.png"
    run("cc", "-O2", "-I", work, package/"png-reader.c", "-ldl", "-o", reader)
    pixel.write_bytes(bytes.fromhex("89504e470d0a1a0a0000000d49484452000000010000000108060000001f15c489"
                                   "0000000d49444154789c63105432fe0f000214016604e0de7f0000000049454e44ae426082"))
    for allowed in (glibc, zlib):
        flags = ["--no-clobber-old-sections", "--allowed-rpath-prefixes", allowed, "--shrink-rpath"]
        baseline = {}
        for alignment in (16, 32):
            data = bytearray(original)
            struct.pack_into("<Q", data, at, alignment)
            source.write_bytes(data)
            run(editor, *flags, "--output", shrunk, source)
            final.write_bytes(data)
            run(editor, *flags, "--build-resolution-cache", final)
            for name, file in (("source",source), ("shrunk",shrunk), ("final",final)):
                contents = file.read_bytes()
                current, value = stack(contents)
                assert value == alignment
                if name != "source":
                    assert run(editor, "--print-rpath", file) == (allowed+"\n").encode()
                readings = run(reader, file, pixel).splitlines()
                assert b"pixel 112233ff" in readings
                if alignment == 16:
                    baseline[name] = contents, readings
                else:
                    reference, expected = baseline[name]
                    offsets = [i for i, (a,b) in enumerate(zip(contents, reference, strict=True)) if a != b]
                    assert offsets == sorted({at,current}) and readings == expected
                    print(allowed.rsplit("/", 2)[-2], name, offsets, digest(contents))
