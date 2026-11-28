"""Run DEBUG at its ordinary phase between the selected ADD and BUILD."""
import argparse
import gzip
from pathlib import Path
import runpy
from shutil import copy2
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
STOP = runpy.run_path(str(HERE / "named-stop.py"))


def check(work, candidate, selected, broader):
    def command(tool, args, src, out):
        return subprocess.run([tool, *args, "--output", out, src], cwd=work, capture_output=True)

    def library(path, source, flags):
        subprocess.run(["cc", "-shared", "-fPIC", "-nostdlib", "-x", "c", "-", *flags, "-o", path],
                       input=source.encode(), check=True)

    official = work / "simple.so"
    subprocess.run(["cc", "-fPIC", "-O2", "-g", "-Wl,--disable-new-dtags", "-shared", "-L.",
                    "-Wl,-z,noexecstack", "tests/simple.c", "-o", official], cwd=ROOT, check=True)
    (work / "src").mkdir()
    (work / "src/patchelf").symlink_to(candidate)
    (work / "tests").mkdir()
    copy2(official, work / "tests/libsimple.so")
    subprocess.run([ROOT / "tests/add-debug-tag.sh"], cwd=work / "tests", check=True,
                   stdout=subprocess.DEVNULL)
    for name, value in [("foo", 41), ("moo", 43)]:
        lib = f"lib{name}.so"
        library(work / lib, f"int value(void) {{ return {value}; }}", [f"-Wl,-soname,{lib}"])
    src = work / "client.so"
    library(src, "extern int value(void); int call(void) { return value(); }",
            [f"-L{work}", "-Wl,--no-as-needed", "-lfoo", f"-Wl,-rpath,{work}"])
    probe = "import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).call())"
    assert subprocess.check_output([sys.executable, "-c", probe, src]) == b"41\n"
    args = ["--print-rpath", "--set-rpath", "$ORIGIN", "--print-needed",
            "--replace-needed", "libfoo.so", "libmoo.so"]
    before, serial, out = (work / name for name in ("before", "serial", "out"))
    old = command(selected, args, src, before)
    assert old.returncode == 0 and old.stdout == str(work).encode() + b"\nlibfoo.so\n"
    assert command(broader, ["--add-debug-tag"], before, serial).returncode == 0
    for order in (["--add-debug-tag", *args], [*args, "--add-debug-tag"]):
        result = command(candidate, order, src, out)
        assert result.returncode == 0 and result.stdout == old.stdout
        assert out.read_bytes() == serial.read_bytes()
        assert subprocess.check_output([sys.executable, "-c", probe, out]) == b"43\n"

    for shift, value in [(0, 211), (1, 0)]:
        data = bytearray(official.read_bytes())
        rows, idx, pos = STOP["stop"](data)
        STOP["ROW"].pack_into(data, pos, 0, 73)
        STOP["ROW"].pack_into(data, pos + 16, 0, 211)
        STOP["enroll"](data, rows, idx, rows[idx][3] + pos - rows[idx][4] + 24 + shift)
        src.write_bytes(data)
        add = ["--print-needed", "--add-needed", "libc.so.6"]
        assert command(selected, add, src, before).returncode == 0
        STOP["guest"](before, value)
        out.write_bytes(b"sentinel")
        result = command(candidate, [*add, "--add-debug-tag"], src, out)
        assert result.stdout == b"libc.so.6\n"
        if shift:
            assert result.returncode == 0
            STOP["guest"](out, value)
        else:
            assert result.returncode and out.read_bytes() == b"sentinel"

    first, bad = work / "first", work / "bad"
    copy2(official, first)
    bad.write_bytes(b"not an ELF")
    result = subprocess.run([candidate, "--add-debug-tag", first, bad], capture_output=True)
    assert result.returncode == 1 and bad.read_bytes() == b"not an ELF"
    assert first.read_bytes() != official.read_bytes()
    out.write_bytes(b"sentinel")
    result = subprocess.run([candidate, "--output", out, "--add-debug-tag", first, bad], capture_output=True)
    assert result.returncode == 1 and out.read_bytes() == b"sentinel"
    copy2(official, work / "--add-debug-tag")
    def literal(tool, name):
        return subprocess.run([tool, "--print-needed", name], cwd=work, capture_output=True)
    assert literal(selected, "--add-debug-tag").stdout == b"libc.so.6\n"
    assert literal(candidate, "--add-debug-tag").returncode == 1
    assert literal(candidate, "./--add-debug-tag").stdout == b"libc.so.6\n"

    dso = ROOT / "research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/libfoo.gz"
    src.write_bytes(gzip.decompress(dso.read_bytes()))
    cache = command(candidate, ["--build-resolution-cache"], src, out)
    assert cache.returncode == 0 and out.read_bytes() == src.read_bytes() and b"no cache written" in cache.stderr
    for pair in (["--add-debug-tag", "--build-resolution-cache"], ["--build-resolution-cache", "--add-debug-tag"]):
        out.write_bytes(b"sentinel")
        result = command(candidate, ["--print-needed", *pair], src, out)
        assert result.returncode == 1 and out.read_bytes() == b"sentinel"
        assert result.stdout == b"libbar.so\nlibc.so.6\n" and b"no cache written" not in result.stderr
    print("Official DEBUG, ordered SET/REPLACE/prints, subscribed ADD, and per-file publication verified.")


def located(work, candidate):
    sys.path.insert(0, str(HERE))
    replay = runpy.run_path(str(HERE / "debug-rows.py"))
    source = ROOT / "research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz"
    data = bytearray(gzip.decompress(source.read_bytes()))
    dynamic = replay["dynamic"]
    pos, _, rows, _ = dynamic(data)
    slot, = [i for i, (tag, _) in enumerate(rows) if tag == 21]
    data[pos + 8 * slot:pos + 8 * len(rows)] = data[pos + 8 * (slot + 1):pos + 8 * (len(rows) + 1)]
    src, out, next_file = (work / n for n in ("mips-in", "mips-out", "mips-next"))
    src.write_bytes(data)
    printed = b"libfoo.so\nlibc.so.6\n"
    assert subprocess.check_output([candidate, "--print-needed", "--add-debug-tag", "--output", out, src]) == printed
    _, base, old, suffix = dynamic(data)
    _, fresh, new, tail = dynamic(out.read_bytes())
    assert new[0] == (21, 0) and len(new) == len(old) + 1 and suffix == tail
    assert replay["notes"](out.read_bytes()) == replay["notes"](data)
    for i, (tag, val) in enumerate(old):
        expected = (base + i*8 + val - (fresh + (i+1)*8)) % 2**32 if tag == replay["REL"] else val
        assert new[i+1] == (tag, expected)
    next_file.write_bytes(b"sentinel")
    result = subprocess.run([candidate, "--print-needed", "--replace-needed", "libfoo.so", "libmoo.so",
                             "--output", next_file, out], capture_output=True)
    assert result.returncode == 1 and result.stdout == printed and next_file.read_bytes() == b"sentinel"
    print("Selected ordered O32 insertion and its subsequent REPLACE refusal verified.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--located", action="store_true", help="also check the ordered O32 tail and following selected rename")
    parser.add_argument("--selected", type=Path, default=ROOT / "theory/.lake/build/bin/patchelf-theory")
    parser.add_argument("--broader", type=Path, default=ROOT / "editor/.lake/build/bin/patchelf")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="selected-debug-entry-") as tmp:
        check(Path(tmp), args.candidate.resolve(), args.selected.resolve(), args.broader.resolve())
        if args.located:
            located(Path(tmp), args.candidate.resolve())
