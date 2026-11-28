"""Compare original loader pointer and declared executable section on the Linux i386 guest."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import resource
import runpy
import signal
import struct
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BINDINGS = HERE.parents[1] / "strict-shorter/program-extent/startup-bindings.py"
guest = runpy.run_path(str(HERE / "i386-startup.py"))
run = guest["run"]
POINTER = "9644968cbc649fc826eeecdb24e2dbfd245db11ac3fb1aa13e9aa5ceba80b4e0"


def prepare(work):
    archived = runpy.run_path(str(BINDINGS))
    archived["prepare"](work, "source")
    path = work / archived["MODULE"]
    src = path.read_text()
    begin, end = src.index("/-- The original non-prelinked"), src.index("/-- Each loader binding")
    src = (src[:begin] + src[end:]).replace("import ElfTheory.LinkedOwners\n", "")
    src = src.replace("        else tables := (← executable f fileSize ps old) :: tables\n", "")
    assert sha256(src.encode()).hexdigest() == POINTER
    path.write_text(src)


def check(section, pointer, work):
    qemu, root, _, library = guest["guest_kit"](work)
    providers = work / "providers"
    providers.mkdir()
    (providers / "libc.so.6").symlink_to(library)
    stock = (guest["FIXTURES"] / "no-rpath-i386").read_bytes()
    elf = guest["Elf"](stock)
    header, plt = elf.section(b".plt")
    rx, rw = 0x80482f6, 0x80492f6
    assert stock[0x298:0x2a0] == struct.pack("<II", 0x8049634, 0x206)
    assert stock[0x644:0x648] == struct.pack("<I", rx) and stock[0x2f6] == 0x68

    def observe(file, status, hello, original):
        search = ["-E", f"LD_LIBRARY_PATH={providers}"] if original else []
        for bind in [[], ["-E", "LD_BIND_NOW=1"]]:
            stdout, _ = run(qemu, "-L", root, *search, *bind, file, status=status)
            assert stdout == (b"Hello world\n" if hello else b"")

    cases = [("section flag", None, None, 0), ("private alias", rw, None, 0),
             ("read RW", rw, rw, 0), ("read RX", rw, rx, 104),
             ("write RX", rx, None, -signal.SIGSEGV)]
    for label, dest, watched, expected in cases:
        src, out = work / "source", work / "edited"
        raw = bytearray(stock)
        if dest is None:
            struct.pack_into("<I", raw, header+8, plt[2] & ~4)
        else:
            struct.pack_into("<I", raw, 0x298, dest)
        if watched is not None:
            raw[0x320:0x326] = b"\xa1" + struct.pack("<I", watched) + b"\xc3"  # main returns *watched.
        src.write_bytes(raw)
        src.chmod(0o755)
        hello = watched is None and expected == 0
        observe(src, expected, hello, True)
        args = ["--set-rpath", "$ORIGIN/providers", "--output", out, src]
        out.unlink(missing_ok=True)
        run(section, *args, status=1)
        assert not out.exists()
        run(pointer, *args)
        assert run(pointer, "--print-rpath", "--print-needed", out)[0] == b"$ORIGIN/providers\nlibc.so.6\n"
        assert guest["resources"](src) == guest["resources"](out)
        assert out.read_bytes()[0x2e0:0x320] == src.read_bytes()[0x2e0:0x320]
        observe(out, expected, hello, False)
        print(label, "source and pointer output, lazy and eager", expected)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="mode", required=True)
    subs.add_parser("prepare").add_argument("work", type=Path)
    cases = subs.add_parser("check")
    cases.add_argument("section", type=Path)
    cases.add_argument("pointer", type=Path)
    args = parser.parse_args()
    if args.mode == "prepare":
        prepare(args.work.resolve())
    else:
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        with TemporaryDirectory(prefix="elf-private-plt-") as directory:
            check(args.section.resolve(), args.pointer.resolve(), Path(directory))
