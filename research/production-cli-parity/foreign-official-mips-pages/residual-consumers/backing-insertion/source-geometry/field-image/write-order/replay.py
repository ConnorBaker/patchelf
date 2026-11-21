"""Replay with the 1f7 native executable or its zstd archive, and the 4.29.1 SDK."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p / ".git").exists())
exe, sdk = (Path(arg).resolve() for arg in sys.argv[1:])
fixture = "research/production-cli-parity/mips-runtime-debug/selected-name-rights/fixtures/occupied-needed.elf.gz"
digest = lambda buf: hashlib.sha256(buf).hexdigest()
occupied = gzip.decompress(subprocess.check_output(["git", "-C", repo, "show", "73ea49ca:" + fixture]))
assert digest(occupied) == "3198294b42d846bf7e7d06896ac9f39b917acfed656c6b0ec25ab65d11fdd29a"
assert "version 4.29.1," in subprocess.check_output([sdk / "bin/lean", "--version"], text=True)

def dynamic(buf):
    pht = struct.unpack_from("<I", buf, 28)[0]
    count = struct.unpack_from("<H", buf, 44)[0]
    tables = [struct.unpack_from("<8I", buf, pht+32*i) for i in range(count)]
    [entry] = [p for p in tables if p[0] == 2]
    return [(pos, *struct.unpack_from("<II", buf, pos))
            for pos in range(entry[1], entry[1]+entry[4], 8)]

def field(rows, tag):
    end = next(i for i, row in enumerate(rows) if row[1] == 0)
    [match] = [(i, off+4, val) for i, (off, t, val) in enumerate(rows[:end]) if t == tag]
    return match

with TemporaryDirectory(prefix="mips-add-order-") as temp:
    work = Path(temp)
    if exe.suffix == ".zst":
        with (work / "patchelf").open("wb") as target:
            subprocess.run(["zstd", "-dq", "-c", exe], stdout=target, check=True)
        exe = work / "patchelf"
        exe.chmod(0o700)
    assert digest(exe.read_bytes()) == "418aeaf9ab808ed5f023efe0d85787b339d065ac6450b95ef369c18c7f3c9def"
    env = dict(os.environ, LEAN_PATH=str(work), PATH=str(sdk / "bin") + ":" + os.environ["PATH"])
    proof = here / "ReachedCopySize.lean"
    subprocess.run([sdk / "bin/lean", "-DwarningAsError=true", "-R", here, "-o",
                    work / "ReachedCopySize.olean", proof], cwd=work, env=env, check=True)
    subprocess.run([sdk / "bin/leanchecker", "ReachedCopySize"], cwd=work, env=env, check=True)
    results = {}
    for layout, byte in [("free", 0), ("occupied", 1)]:
        old = bytearray(occupied)
        old[2008] = byte
        assert dynamic(old)[28:30] == [(764, 0, 0), (772, 1, 205)]
        for spare in [False, True]:
            src, dest = work / "source", work / "result"
            buf = bytearray(old)
            if spare:
                buf[772:780] = bytes(8)
            src.write_bytes(buf)
            dest.write_bytes(b"sentinel")
            result = subprocess.run([exe, "--add-needed", "a-unique-lib-for-table-comp.so",
                                     "--output", dest, src], capture_output=True)
            assert src.read_bytes() == buf and not result.stdout
            if not spare:
                assert result.returncode == 1 and result.stderr == b"patchelf: missing spare dynamic row\n"
                assert dest.read_bytes() == b"sentinel"
                continue
            assert result.returncode == 0 and not result.stderr
            out = dest.read_bytes()
            assert len(out) == (71420 if byte == 0 else 136956)
            before, after = dynamic(buf), dynamic(out)
            assert field(before, 5) == (10, 624, 4195376) and field(after, 5) == (11, 632, 4196312)
            assert field(before, 10) == (12, 640, 218) and field(after, 10) == (13, 648, 249)
            assert after[0][1:] == (1, 218) and out[2008+218:2008+249] == b"a-unique-lib-for-table-comp.so\0"
            results[layout] = [digest(old), digest(buf), digest(out)]
    assert results == json.loads((here / "results.json").read_bytes())
    print(json.dumps(results, indent=2))
