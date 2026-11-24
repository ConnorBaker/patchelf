"""Exercise user-visible argv ordering with an upstream many-syms library."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def exercise(tool, source, *, static_error):
    with tempfile.TemporaryDirectory() as temp:
        d = Path(temp)
        for name in ("first", "last"):
            shutil.copyfile(source, d / name)
        (d / "dest").write_bytes(b"protected")
        (d / "filename").write_bytes(b"out")
        (d / "@literal").write_bytes(b"\t f1\vq1 ignored@extra\r\n\f\t\nignored\n")
        (d / "second").write_bytes(b"f2 q2\nunknown\xff absent")
        (d / "empty").write_bytes(b"\ninvalid")
        (d / "missing-pair").write_bytes(b"f2 q2\n   f1 ")
        (d / "duplicate").write_bytes(b"f1 bad@pair")
        (d / "version").write_bytes(b"f2 z@version")
        rename = "--rename-dynamic-symbols"
        count = 0

        def run(args, output=b"", error=None, warning=b""):
            nonlocal count
            p = subprocess.run([tool, *args], cwd=d, capture_output=True)
            expected = (0, output, warning) if error is None else (1, output, b"patchelf: " + error + b"\n")
            assert (p.returncode, p.stdout, p.stderr) == expected, (args, expected, p)
            count += 1

        def names(name):
            out = subprocess.check_output(["nm", "-D", "--defined-only", d / name])
            return {line.split()[-1] for line in out.splitlines()}

        run([rename], error=b"missing argument")
        run([rename, "not-here", "--output", "dest", "first", "last"],
            error=b"Cannot open map file not-here: No such file or directory")
        run([rename, "empty"], error=b"missing filename")
        run([rename, "missing-pair", "first"], error=b"missing-pair:2: Map file line is missing the second element")
        run([rename, "@literal", rename, "duplicate", "first"],
            error=b"duplicate:1: Name 'f1' appears twice in the map file")
        run([rename, "version", "first"], error=b"version:1: Name pair contains version tag: f2 z@version")
        run(["--output", "dest", "--set-rpath", "a", "--add-rpath", "b", "first", "last"],
            error=b"--output option only allowed with single input file")
        assert (d / "dest").read_bytes() == b"protected"
        run(["--print-os-abi", rename, "@literal", rename, "second", "--output", "@filename", "first"], b"System V\n")
        assert {b"q1", b"q2", b"f3"} <= names("out") and not names("out") & {b"f1", b"f2"}
        assert digest(d / "first") == digest(source)
        run(["--print-os-abi", rename, "@literal", "first", "no-ELF", "last"], b"System V\n",
            b"getting info about 'no-ELF': No such file or directory")
        assert b"q1" in names("first") and b"f1" not in names("first")
        assert digest(d / "last") == digest(source)
        run(["--print-os-abi", "--set-os-abi", "Linux", "first", "first"], b"System V\nLinux\n")
        stamp = 946684800000000000
        os.utime(d / "last", ns=(stamp, stamp))
        run([rename, "empty", "last"])
        assert digest(d / "last") == digest(source) and (d / "last").stat().st_mtime_ns == stamp
        run(["--print-os-abi", "--output", "", "first", "last"], b"Linux\nSystem V\n")
        assert digest(d / "last") == digest(source) and (d / "last").stat().st_mtime_ns != stamp
        (d / "chain").write_bytes(b"f1 f2\nf2 q2\n")
        run(["--print-os-abi", "--build-resolution-cache", rename, "chain", "--output", "chain-lib", "last"],
            b"System V\n", warning=b"warning: --build-resolution-cache: no DT_NEEDED entries or run path to resolve; no cache written\n")
        def functions(file):
            listing = subprocess.check_output(["nm", "-D", "--defined-only", d / file])
            return {name: address for address, _, name in (line.split() for line in listing.splitlines())}
        original, changed = functions("last"), functions("chain-lib")
        assert b"f1" not in changed and changed[b"f2"] == original[b"f1"] and changed[b"q2"] == original[b"f2"]
        subprocess.run(["cc", "-x", "c", "-", "-nostdlib", "-static", "-Wl,-e,_start", "-o", d / "static"],
                       input=b"void _start(void) {}\n", check=True)
        abi = subprocess.check_output([tool, "--print-os-abi", d / "static"])
        run(["--print-os-abi", rename, "empty", "--output", "dest", "static"], abi, static_error)
        assert (d / "dest").read_bytes() == b"protected"
        return count


if __name__ == "__main__":
    oracle, editor, library = map(lambda p: Path(p).resolve(), sys.argv[1:])
    for tool, error in ((oracle, b"cannot find section '.dynsym'"), (editor, b"requires one PT_DYNAMIC")):
        print(digest(tool), exercise(tool, library, static_error=error), "commands", digest(library))
