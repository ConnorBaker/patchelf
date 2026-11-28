"""Reopen three official files in both edit orders and build the small MIPSel alternative."""
import argparse
from hashlib import sha256
from pathlib import Path
import resource
import runpy
import shutil
import signal
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FIXTURES = ROOT / "tests/no-rpath-prebuild"
sys.path.insert(0, str(ROOT / "theory/tests"))
from needed_version import upstream
from needed_wire import ENV, run, tags

sections = runpy.run_path(str(HERE / "symbol-relocations.py"))
reading = runpy.run_path(str(HERE / "section-symbols.py"))["reading"]
INTERP = b"/lib/ld-linux-aarch64.so.1"
RUNPATH = b"/foo:/bar:/xxxxxxxxxxxxxxx"
OLD, NEW = b"libc.so.6", b"libc.so.7"


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def after_pool(first, output):
    data, width, endian, shoff, shent, _, rows = sections["table"](first)
    assert (width, endian) == (4, "<")
    ordinal, interp = rows[".interp"]
    tail_ordinal, tail = max(rows.values(), key=lambda item: item[1][4])
    pool = rows[".dynstr"][1]
    start = pool[4] + pool[5]
    assert (tail_ordinal, tail[4], tail[8]) == (rows[".strtab"][0], start, 1)
    assert start + tail[5] == len(data)
    phoff = struct.unpack_from("<I", data, 28)[0]
    phent, count = struct.unpack_from("<HH", data, 42)
    assert (phoff, phent, count) == (52, 32, 9)
    programs = [(pos, struct.unpack_from("<8I", data, pos)) for pos in range(phoff, phoff + phent * count, phent)]
    (loadpos, load), = [(pos, p) for pos, p in programs if p[0] == 1 and p[1] + p[4] == start]
    (progpos, prog), = [(pos, p) for pos, p in programs if p[0] == 3]
    assert load[4] == load[5] and load[6] == 5
    assert prog[1:3] == (interp[4], interp[3]) and prog[4:6] == (interp[5], interp[5])
    va, pa = (base + start - load[1] for base in load[2:4])
    _, symbol = sections["static_symbol"](data, width, endian, rows, ".interp")
    assert reading(first)[:2] == (interp[3], [interp[3]])
    raw = INTERP + b"\0"
    out = bytearray(data[:start] + raw + data[start:])
    struct.pack_into("<I", out, shoff + tail_ordinal * shent + 16, start + len(raw))
    struct.pack_into("<II", out, loadpos + 16, load[4] + len(raw), load[5] + len(raw))
    struct.pack_into("<III", out, shoff + ordinal * shent + 12, va, start, len(raw))
    struct.pack_into("<IIIII", out, progpos + 4, start, va, pa, len(raw), len(raw))
    struct.pack_into("<I", out, symbol, va)
    assert out[interp[4]:interp[4]+interp[5]] == data[interp[4]:interp[4]+interp[5]]
    output.write_bytes(out)
    output.chmod(first.stat().st_mode & 0o777)


def final_reads(reference, file, needed):
    argv = ["--print-interpreter", "--print-rpath", "--print-needed"]
    assert run(reference, *argv, file).stdout.splitlines() == [INTERP, RUNPATH, needed]
    assert tags(file)[0] == [needed]
    assert b"[Requesting program interpreter: " + INTERP + b"]" in run("readelf", "-lW", file).stdout
    addr, values, raw, _ = reading(file)
    assert values == [addr] and raw == INTERP + b"\0"


def rename(selected, reference, file, ref_expected, selected_expected):
    final_reads(reference, file, OLD)
    for tool, expected in [(reference, ref_expected), (selected, selected_expected)]:
        target = file.with_name(file.name + "-by-" + tool.name)
        reply = subprocess.run([tool, "--replace-needed", OLD, NEW, "--output", target, file],
                               env=ENV, capture_output=True)
        assert reply.returncode == expected, (file, tool, reply.stderr)
        if expected == 0:
            final_reads(reference, target, NEW)
        else:
            assert not target.exists()
            if expected == -signal.SIGABRT:
                assert b"lastReplaced + 1 < shdrs.size()" in reply.stderr
    print(file.name, file.stat().st_size, digest(file), ref_expected, selected_expected)


def compare(selected, broader, reference, directory, save):
    files = sorted(FIXTURES.glob("no-rpath-*"))
    widths = []
    admitted = {"print": [], "first": [], "after-interpreter": [], "combined": []}
    for file in files:
        data, _, _, _, _, _, rows = sections["table"](file)
        interp = rows[".interp"][1]
        assert interp[1] == 1 and interp[2] & 2 and interp[4] + interp[5] <= len(data)
        assert rows[".dynstr"][0] != rows[".interp"][0]
        widths.append(interp[5])
        arch = file.name.removeprefix("no-rpath-")
        part, out = directory / "interpreter-only", directory / "inventory"
        set_interp = [broader, "--page-size", "4096", "--set-interpreter", INTERP]
        set_first = [selected, "--set-rpath", RUNPATH, "--output", out]
        run(*set_interp, "--output", part, file)
        for family, cmd in [
            ("print", [selected, "--page-size", "4096", "--print-rpath", file]),
            ("first", [*set_first, file]),
            ("after-interpreter", [*set_first, part]),
            ("combined", [*set_interp, "--set-rpath", RUNPATH, "--output", out, file]),
        ]:
            if subprocess.run(cmd, env=ENV, capture_output=True).returncode == 0:
                admitted[family].append(arch)
    assert len(widths) == 16 and len(INTERP) + 1 not in widths
    assert admitted["print"] == [] and len(admitted["combined"]) == 16
    assert admitted["first"] == ["amd64", "kfreebsd-amd64", "mips", "mipsel"]
    assert admitted["after-interpreter"] == ["amd64", "kfreebsd-amd64"]
    print("Original counted section extents", sorted(set(widths)), "requested", len(INTERP) + 1)
    print("Admitted official files", admitted)
    assert run(broader, "--page-size", "4096", "--print-interpreter", broader).stdout == INTERP + b"\n"
    for arch in ["amd64", "mips", "mipsel"]:
        original = FIXTURES / ("no-rpath-" + arch)
        part = directory / (arch + "-interp")
        first = directory / (arch + "-first")
        combined = directory / (arch + "-combined")
        forward, reverse = [directory / (arch + order) for order in ("-forward", "-reverse")]
        set_interp = [broader, "--page-size", "4096", "--set-interpreter", INTERP]
        set_path = [selected, "--set-rpath", RUNPATH]
        run(*set_interp, "--set-rpath", RUNPATH, "--output", combined, original)
        run(*set_interp, "--output", part, original)
        forward.write_bytes(b"destination sentinel")
        result = subprocess.run([*set_path, "--output", forward, part], env=ENV, capture_output=True)
        run(*set_path, "--output", first, original)
        run(*set_interp, "--output", reverse, first)
        selected_rename = 0 if arch == "amd64" else 1
        rename(selected, reference, combined, -signal.SIGABRT, selected_rename)
        rename(selected, reference, reverse, 0, selected_rename)
        if arch == "amd64":
            assert result.returncode == 0 and forward.read_bytes() == reverse.read_bytes()
            rename(selected, reference, forward, 0, selected_rename)
        else:
            assert result.returncode == 1 and forward.read_bytes() == b"destination sentinel"
        if arch == "mipsel":
            out = directory / "mipsel-after-pool"
            assert digest(first) == "7861237439b792b0f4ce5ca56f45c9bfd978975b9872231b67c31b9a3c1cce88"
            after_pool(first, out)
            assert digest(out) == "05faa9f28a621da35cffa4a96b371e29f3d766b359e13ab87dd51e839bfd7fcb"
            rename(selected, reference, out, 0, selected_rename)
            if save:
                shutil.copy2(out, save)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("selected", type=Path)
    cli.add_argument("broader", type=Path)
    cli.add_argument("--output", type=Path, help="save the 8,975-byte MIPSel result here")
    args = cli.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with TemporaryDirectory(prefix="elf-interpreter-after-pool-") as tmp:
        print("Selected and broader", digest(args.selected), digest(args.broader))
        compare(args.selected.resolve(), args.broader.resolve(), upstream(Path(tmp)), Path(tmp), args.output)
