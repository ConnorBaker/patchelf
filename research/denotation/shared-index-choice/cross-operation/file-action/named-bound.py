"""Isolate the named .dynstr bound from the two consumers requesting a dependency spelling."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from cases import NEEDED_WORD
from native import digest, fixtures, loader
from upstream import watched


def separated(original, length):
    data = bytearray(original)
    sections, = struct.unpack_from("<Q", data, 40)
    assert not any(data[0x3000:0x3220])
    data[0x3000:0x3220] = data[0x1000:0x1220]
    data[0x3000 + 455:0x3000 + 457] = bytes(2)
    struct.pack_into("<QQQ", data, sections + 5 * 64 + 16, 0x3000, 0x3000, length)
    struct.pack_into("<QQ", data, 64 + 2 * 56 + 32, 0x3220, 0x3220)
    return data


def names(data):
    shoff, = struct.unpack_from("<Q", data, 40)
    count, strings = struct.unpack_from("<HH", data, 60)
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + n * 64) for n in range(count)]
    shstr = sections[strings][4]
    named, = [s for s in sections if data[shstr + s[0]:data.index(0, shstr + s[0])] == b".dynstr"]
    assert named == sections[5]
    dynamic, = [s for s in sections if s[1] == 6]
    linked = sections[dynamic[6]][4]
    rows = list(struct.iter_unpack("<QQ", data[dynamic[4]:dynamic[4] + dynamic[5]]))
    rows = rows[:next(i for i, (tag, _) in enumerate(rows) if tag == 0)]
    tag, index = rows[0]
    assert tag == 1 and dynamic[4] + 8 == NEEDED_WORD
    address, = [value for tag, value in rows if tag == 5]
    phoff, = struct.unpack_from("<Q", data, 32)
    phnum, = struct.unpack_from("<H", data, 56)
    segments = [struct.unpack_from("<IIQQQQQQ", data, phoff + n * 56) for n in range(phnum)]
    mapping, = [p for p in segments if p[0] == 1 and p[3] <= address < p[3] + p[5]]
    runtime = mapping[2] + address - mapping[3]
    def read(pool):
        at = pool + index
        return data[at:data.index(0, at)]
    return index, read(runtime), read(linked), read(named[4])


def check(lean, certificate=None):
    repo = Path(subprocess.check_output(
        ["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
    with tempfile.TemporaryDirectory(prefix="patchelf-independent-dynstr-") as tmp:
        root = Path(tmp)
        native_hash = "fcecbbb90c6d4bfa78cd845ff32135946fcaf1134fa868054aee15e349e42fd8"
        archive = Path.home() / ".cache/patchelf-research/verified-native" / native_hash / "patchelf.zst"
        native = root / "validator"
        subprocess.run(["zstd", "-dq", archive, "-o", native], check=True)
        native.chmod(0o700)
        assert digest(native.read_bytes()) == native_hash
        fixtures(repo, root)
        raw = (root / "watch").read_bytes()
        smaller, larger = (separated(raw, n) for n in (456, 457))
        assert sum(a != b for a, b in zip(smaller, larger, strict=True)) == 1
        for length, data in [(456, smaller), (457, larger)]:
            src, dst = root / f"in{length}", root / f"out{length}"
            src.write_bytes(data)
            dst.write_bytes(b"KEEP")
            assert names(data) == (200, b"libboth.so", b"libother.so", b"libboth.so")
            validate = [native, "validate"]
            result = subprocess.run([*validate, src], capture_output=True, text=True)
            assert result.returncode == 0, (result.stdout, result.stderr)
            loader(src)
            result = subprocess.run(
                [lean, "--run", HERE / "FileRun.lean", "25:50", "--",
                 "--replace-needed", "libboth.so", "libboth.so:x",
                 "--replace-needed", "libother.so", "libother.so:x", "--output", dst, src],
                capture_output=True, text=True)
            assert src.read_bytes() == data
            if length == 456:
                assert result.returncode == 1 and result.stderr.strip() == (
                    "patchelf: dynamic string table index out of bounds") and dst.read_bytes() == b"KEEP"
            else:
                expected = bytearray(data)
                struct.pack_into("<Q", expected, NEEDED_WORD, 456)
                assert result.returncode == 0 and not result.stderr and dst.read_bytes() == expected
                assert names(expected) == (456, b"libboth.so:x", b"libother.so:x", b"")
                assert [row[-1] for row in watched(dst)] == [200, 200]
                subprocess.run([*validate, dst], capture_output=True, check=True)
                loader(dst)
            if certificate is not None:
                certified = root / f"certified{length}"
                certified.write_bytes(b"KEEP")
                proof = subprocess.run([lean, "--run", certificate, src, certified],
                                       capture_output=True, text=True)
                assert certified.read_bytes() == dst.read_bytes() and src.read_bytes() == data
                if length == 456:
                    assert proof.returncode == 1 and "new index exceeds named dynstr" in proof.stderr
                else:
                    assert proof.returncode == 0 and "certified and published 70912 bytes" in proof.stdout
            print(length, digest(data), result.returncode, digest(dst.read_bytes()), flush=True)


if __name__ == "__main__":
    check(*sys.argv[1:])
