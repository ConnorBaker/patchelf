"""Reopen the same package after a provider query is required or excluded."""
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "theory/tests"))
from named_needed import READERS, calls, check, views

def replay(base, reference, tool):
    check(base, None, reference)
    with chdir(base / "A"):
        src, out = Path("different.so").resolve(), Path("published.so").resolve()
        original = src.read_bytes()
        assert calls(src, "x", True) == (31,46,7)

        def edit(exe, flags, expected, name, path, queried=None):
            out.write_bytes(b"prior destination")
            log = Path("syscalls")
            args = ["strace", "-f", "-qq", "-s", "4096", "-e", "trace=%file", "-o", log, exe,
                    "--shrink-rpath", *flags, "--output", out, src]
            result = subprocess.run(args, capture_output=True)
            assert result.returncode == expected, result.stderr
            original_path = subprocess.check_output([reference, "--print-rpath", src])
            assert result.stdout == (original_path if "--print-rpath" in flags else b"")
            if queried is not None:
                events = log.read_text().splitlines()
                assert any('"/proc/self/exe"' in e and "openat(" in e for e in events) == queried
            if expected:
                assert out.read_bytes() == b"prior destination"
            else:
                assert subprocess.check_output([reference, "--print-needed", out]) == name+b"\n"
                assert subprocess.check_output([reference, "--print-rpath", out]) == path+b"\n"
                assert calls(out, "x", True) == (31,46,7)

        edit(tool, [], 0, b"red", b"$ORIGIN")
        assert out.read_bytes() == original
        # /proc/self/exe supplies a real ELF to either editing process. Its
        # dynamic loader still elects libold.so through the independent string table.
        data = bytearray(original)
        _, sections = READERS["rows"](data)
        label = sections[struct.unpack_from("<H", data, 62)[0]][1][4]
        shadow, = [s for _,s in sections if READERS["spelling"](data, label+s[0]) == b".dynstr"]
        index = views(src)[2]
        data[shadow[4]+index:shadow[4]+index+9] = b"self/exe\0"
        assert data.count(b"$ORIGIN\0") == 2
        src.write_bytes(data.replace(b"$ORIGIN\0", b"/proc:.\0"))
        assert calls(src, "x", True) == (31,46,7)
        edit(reference, [], 0, b"self/exe", b"/proc:.", True)
        edit(tool, [], 1, None, None, False)
        edit(tool, ["--allowed-rpath-prefixes", "/excluded"], 0, b"self/exe", b".", False)
        result = out.read_bytes()
        edit(tool, ["--print-rpath","--allowed-rpath-prefixes", "/excluded"], 0, b"self/exe", b".", False)
        assert out.read_bytes() == result

if __name__ == "__main__":
    ref, editor = (Path(arg).resolve() for arg in sys.argv[1:])
    with TemporaryDirectory(prefix="elf-shrink-inputs-") as directory:
        replay(Path(directory), ref, editor)
