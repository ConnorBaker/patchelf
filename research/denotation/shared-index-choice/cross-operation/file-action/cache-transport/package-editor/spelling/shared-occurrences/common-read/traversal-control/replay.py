"""Recreate and assert the traversal discriminator against the selected compiled proof."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CASES = runpy.run_path(str(HERE.parents[1] / "cases.py"))
STRICT = "cafaa73a5d3e47bf517cd02c33cf955c2646dd782b135c8371af8b3283a4cc06"
DUPLICATE = "8a5c73a17153f12bae648d2754e6c0d736cc5676123a12fe200ab15abe299ae6"


def run(lean, word):
    with TemporaryDirectory(prefix="patchelf-traversal-control-") as tmp:
        directory = Path(tmp)
        CASES["FIXTURE"]["fixtures"](CASES["ROOT"], directory)
        source = (directory / "strict").read_bytes()
        assert hashlib.sha256(source).hexdigest() == STRICT
        _, sections, names = CASES["FIXTURE"]["CACHE"]["sections"](source)
        dynamic = names.index(b".dynamic")
        offset = sections[dynamic][4]
        sht, = struct.unpack_from("<Q", source, 40)
        width, = struct.unpack_from("<H", source, 58)
        assert width == 64
        duplicate = bytearray(source)
        assert struct.unpack_from("<QQ", source, offset+26*16) == (0x6ffffff9,4)
        struct.pack_into("<QQ", duplicate, offset+26*16, 1, 200)
        struct.pack_into("<Q", duplicate, CASES["GRID"]["RUNPATH"], 0)
        assert hashlib.sha256(duplicate).hexdigest() == DUPLICATE
        (directory / "two-changed").write_bytes(duplicate)
        bad = bytearray(source)
        assert struct.unpack_from("<Q", source, offset+9*16)[0] == 5
        assert struct.unpack_from("<I", source, sht+width*dynamic+40)[0] == sections[dynamic][6]
        struct.pack_into("<I", bad, sht+width*dynamic+40, 9999)
        (directory / "bad-link").write_bytes(bad)
        coordinate = bytearray(source)
        struct.pack_into("<Q", coordinate, offset+9*16, 10)
        (directory / "bad-coordinate").write_bytes(coordinate)
        struct.pack_into("<Q", bad, offset+9*16, 10)
        (directory / "two-bad").write_bytes(bad)
        other = bytearray(source)
        struct.pack_into("<H", other, 18, 62)
        (directory / "x86").write_bytes(other)
        (directory / "short").write_bytes(source[:4])
        env = dict(os.environ, LEAN_PATH=str(word))
        cmd = [lean, "-DwarningAsError=true", "-DmaxHeartbeats=200000", "--run", HERE / "Traversal.lean", directory]
        result = subprocess.run(cmd, cwd=directory, env=env, capture_output=True, text=True)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        output = result.stdout
        assert output == (HERE / "expected.log").read_text(), output
        print(output, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=lambda x: Path(x).resolve())
    parser.add_argument("word", type=lambda x: Path(x).resolve())
    args = parser.parse_args()
    run(args.lean, args.word)
