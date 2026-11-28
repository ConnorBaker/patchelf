"""Run the actual stack and interpreter commands on native GNU/Linux ELF64LE cat."""
from argparse import ArgumentParser
from pathlib import Path
import os
import struct
import subprocess
from tempfile import TemporaryDirectory


def originals(directory, host):
    original = host.read_bytes()
    assert original[:6] == b"\x7fELF\x02\x01"
    word = lambda fmt, pos: struct.unpack_from("<" + fmt, original, pos)
    phoff, = word("Q", 32)
    stride, count = word("HH", 54)
    bases = [phoff + i * stride for i in range(count)]
    rows = [word("II6Q", pos) for pos in bases]
    index = next(i for i in range(1, count - 1)
                 if [r[0] for r in rows[i-1:i+2]] == [4, 0x6474e550, 0x6474e551])
    first, second = bases[index:index+2]
    interp = next(i for i, r in enumerate(rows) if r[0] == 3)
    old = rows[interp]
    (directory / "ld").symlink_to(os.fsdecode(original[old[2]:old[2]+old[5]-1]))
    (directory / "i").symlink_to((directory / "ld").resolve())
    load = next(r for r in rows if r[0] == 1 and r[2] <= first-3 < r[2]+r[5])
    shoff, = word("Q", 40)
    shsize, shnum, labels = word("HHH", 58)
    shrows = [word("II4QII2Q", shoff+i*shsize) for i in range(shnum)]
    strings = shrows[labels][4]
    section = next(shoff+i*shsize for i, r in enumerate(shrows)
                   if original[strings+r[0]:].split(b"\0", 1)[0] == b".interp")
    cases = [
        ("first-nul", False, None, True, second),
        ("last-nul", True, None, True, first),
        ("raw-flags", True, 4, True, second),
        ("raw-neighbor", True, 5, True, first),
        ("sole-conflict", False, None, False, None),
        ("sole-compatible", True, None, False, first),
        ("sole-subscriber", True, 4, False, None),
        ("split-agreement", False, None, True, second),
        ("split-clipped", False, None, True, second),
        ("split-agreement-sole", False, None, False, None),
    ]
    for label, padded, raw, spare, winner in cases:
        data = bytearray(original)
        # The preceding PT_NULL stores the pathname prefix in its unused alignment field.
        struct.pack_into("<I", data, bases[index-1], 0)
        data[first:second+stride] = bytes(2*stride)
        pos = first - (3 if padded else 2)
        data[pos:pos+3] = b"ld\0"
        if not spare:
            struct.pack_into("<I", data, second, 0x60000044)
        va = load[3] + pos-load[2]
        nominal = pos
        kernel_name = b"ld"
        width = first+9-pos if padded else 3
        name_va = va
        if label.startswith("split"):
            kernel_name = b"i" if label == "split-clipped" else b"ld"
            nominal, name_va = old[2], old[3]
            width = len(kernel_name)+1
            data[nominal:nominal+width] = kernel_name + b"\0"
        struct.pack_into("<5Q", data, bases[interp]+8, nominal, va, va, width, width)
        struct.pack_into("<QQQ", data, section+16, name_va, nominal, len(kernel_name)+1)
        if raw is not None:
            # A separately enrolled one-byte named-directory payload.
            assert shoff+shnum*shsize == len(data) and shsize == 64
            data.extend(struct.pack("<II4QII2Q", 0, 1, 0, 0, first+raw, 1, 0, 0, 1, 0))
            struct.pack_into("<H", data, 60, shnum+1)
        file = directory / label
        file.write_bytes(data)
        file.chmod(0o755)
        yield file, kernel_name, raw, winner, first, second


def run(directory, *argv, env=None):
    return subprocess.run(argv, cwd=directory, env=os.environ | (env or {}), capture_output=True)


def observe(file):
    # Inspect the actual startup registration with main entered and LD_BIND_NOW enabled.
    actual = run(file.parent, file, "/proc/self/maps", env={"LD_DEBUG": "libs", "LD_BIND_NOW": "1"})
    assert actual.returncode == 0, actual.stderr
    stack = next(row.split()[1] for row in actual.stdout.splitlines() if b"[stack]" in row)
    name = next(row.split(b"calling init: ", 1)[1] for row in actual.stderr.splitlines() if b"calling init: " in row)
    return stack, name


def check(work, baseline, candidate, host):
    out, witness = work/"output", work/"witness"
    for dest in (out, witness):
        dest.touch()
        dest.chmod(0o755)
    for src, name, raw, winner, first, second in originals(work, host):
        original = src.read_bytes()
        assert observe(src) == (b"rw-p", b"ld")
        assert run(work, baseline, "--print-interpreter", src).stdout == name+b"\n"
        assert run(work, baseline, "--print-execstack", src).stdout == b"execstack: ?\n"
        out.write_bytes(b"old destination")
        argv = ["--set-execstack", "--output", out, src]
        before = run(work, baseline, *argv)
        if src.name.startswith("split"):
            assert before.returncode == 0 and observe(out) == (b"rwxp", b"ldQ\xe5td\x07")
            assert run(work, baseline, "--print-interpreter", out).stdout == name+b"\n"
        else:
            assert before.returncode != 0 and out.read_bytes() == b"old destination"
        out.write_bytes(b"old destination")
        query = run(work, candidate, "--print-execstack", *argv)
        assert query.returncode == 0 and query.stdout == b"execstack: ?\n" and out.read_bytes() == original
        for flags in ([], ["--print-interpreter"]):
            out.write_bytes(b"old destination")
            result = run(work, candidate, *flags, *argv)
            assert result.stdout == (name+b"\n" if flags else b"")
            assert (result.returncode == 0) == (winner is not None)
            if winner is None:
                assert out.read_bytes() == b"old destination"
                continue
            expected = bytearray(original)
            struct.pack_into("<I", expected, winner, 0x6474e551)
            expected[winner+4], expected[winner+48] = 7, 1
            assert out.read_bytes() == expected and observe(out) == (b"rwxp", b"ld")
            own = run(work, out, "/proc/self/exe")
            assert own.returncode == 0 and own.stdout == expected
            if raw is not None:
                assert own.stdout[first+raw] == original[first+raw]
            repeat = run(work, candidate, "--set-execstack", "--output", witness, out)
            assert repeat.returncode == 0 and witness.read_bytes() == expected
            clear = run(work, candidate, "--clear-execstack", "--output", witness, out)
            assert clear.returncode == 0 and observe(witness) == (b"rw-p", b"ld")
            assert run(work, candidate, "--print-execstack", witness).stdout == b"execstack: -\n"
        if src.name == "split-clipped":
            for alias in ("ld", "i"):
                target = work/alias
                parked = work/(alias+".parked")
                target.rename(parked)
                try:
                    for image in (src, out):
                        if alias == "ld":
                            assert observe(image)[1] == b"ld"
                        else:
                            try:
                                run(work, image, "/dev/null")
                            except FileNotFoundError:
                                pass
                            else:
                                raise AssertionError("the kernel opened a withdrawn interpreter")
                finally:
                    parked.rename(target)
        print(src.name, "spares", first, second, "published ordinal at", winner)


def existing_marker(work, baseline, candidate):
    # One unique flag byte is also an interior byte of glibc's registered loader name.
    source = bytearray((work/"split-clipped").read_bytes())
    phoff, = struct.unpack_from("<Q", source, 32)
    stride, count = struct.unpack_from("<HH", source, 54)
    rows = list(range(phoff, phoff+stride*count, stride))
    first = next(r for r in rows if source[r:r+stride] == bytes(stride))
    interp = next(r for r in rows if struct.unpack_from("<I", source, r)[0] == 3)
    va, = struct.unpack_from("<Q", source, interp+16)
    # The generated clipped source's p_vaddr originally points at first-2.
    struct.pack_into("<QQ", source, interp+16, va+5, va+5)
    struct.pack_into("<I", source, first, 0x6474e551)
    source[first+4], source[first+48] = 6, 1
    src = work/"marked"
    src.write_bytes(source)
    src.chmod(0o755)
    assert observe(src) == (b"rw-p", b"d\x06")
    for tool in (baseline, candidate):
        out = work/"output"
        edit = run(work, tool, "--set-execstack", "--output", out, src)
        assert edit.returncode == 0 and observe(out) == (b"rwxp", b"d\x07")
        assert run(work, tool, "--print-interpreter", out).stdout == b"i\n"
        delta = [i for i, (a, b) in enumerate(zip(source, out.read_bytes(), strict=True)) if a != b]
        assert delta == [first+4]
    print("Existing marker sets its flag and changes the registered name on both editors")


def shallow_source(work, baseline, candidate, host):
    source = bytearray(host.read_bytes())
    phoff, = struct.unpack_from("<Q", source, 32)
    stride, count = struct.unpack_from("<HH", source, 54)
    rows = range(phoff, phoff+stride*count, stride)
    note = next(i for i in rows if struct.unpack_from("<I", source, i)[0] == 4)
    # ELF permits other PT_NULL fields to be unspecified. The actual kernel ignores them.
    struct.pack_into("<I", source, note, 0)
    struct.pack_into("<Q", source, note+8, len(source)+123)
    image = work/"unused-range"
    image.write_bytes(source)
    image.chmod(0o755)
    for tool in (baseline, candidate):
        interp = run(work, tool, "--print-interpreter", image)
        assert interp.returncode == 0
        out = work/"output"
        unchanged = run(work, tool, "--set-interpreter", os.fsdecode(interp.stdout.rstrip()),
                        "--output", out, image)
        assert unchanged.returncode and b"extent exceeds file" in unchanged.stderr, unchanged.stderr
        assert run(work, tool, "--print-execstack", image).stdout == b"execstack: -\n"
        assert run(work, tool, "--set-execstack", "--output", out, image).returncode == 0
        assert observe(out)[0] == b"rwxp"
    print("Ignored PT_NULL range: kernel executes, both stack editors work, full program-directory decode refuses")


def stock(work, baseline, candidate):
    fixtures = Path(__file__).resolve().parents[3]/"tests/no-rpath-prebuild"
    accepted = 0
    for src in sorted(fixtures.glob("no-rpath-*")):
        for flag in ("--print-execstack", "--set-execstack", "--clear-execstack"):
            answers = []
            for tool in (baseline, candidate):
                out = work/"output"
                out.write_bytes(b"sentinel")
                r = run(work, tool, flag, "--output", out, src)
                answers.append((r.returncode, r.stdout, r.stderr, out.read_bytes()))
            assert answers[0] == answers[1], (src, flag)
            accepted += answers[0][0] == 0
    assert len(list(fixtures.glob("no-rpath-*"))) == 16
    print("Matched exit, stdout, stderr and complete bytes on 48 upstream inputs/flags,", accepted, "successes")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--cat", default=Path("/bin/cat"), type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-stack-fields-") as temp:
        check(Path(temp), args.baseline.resolve(), args.candidate.resolve(), args.cat.resolve())
        existing_marker(Path(temp), args.baseline.resolve(), args.candidate.resolve())
        shallow_source(Path(temp), args.baseline.resolve(), args.candidate.resolve(), args.cat.resolve())
        stock(Path(temp), args.baseline.resolve(), args.candidate.resolve())
