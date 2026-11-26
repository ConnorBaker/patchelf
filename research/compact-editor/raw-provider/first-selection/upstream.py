"""Compare upstream SHRINK spelling with the directory used by a live glibc DSO."""
import argparse
import hashlib
import os
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory


def replay(root, cpp, lean):
    env = {"PATH": os.environ["PATH"], "LC_ALL": "C"}
    cwd, good, wrong, missing, raw = [root / n for n in ("cwd", "allowedX", "elf32", "absent", os.fsdecode(b"\xff-allowedX"))]
    for d in (cwd, good, wrong, missing, raw):
        d.mkdir()
    lib = "libshrink-audit.so"
    assert not (Path("/") / lib).exists()

    def run(*args, check=True, **kwargs):
        return subprocess.run(args, check=check, capture_output=True, cwd=cwd, env=env, **kwargs)

    def provider(d, value, *flags):
        run("cc", *flags, "-shared", "-fPIC", "-nostdlib", "-Wl,-soname," + lib, "-x", "c", "-", "-o", d/lib,
            input=f"int selected(void) {{ return {value}; }}".encode())

    provider(cwd, 31)
    provider(good, 79)
    provider(raw, 91)
    original, src, out = [root / n for n in ("original.so", "input.so", "output.so")]
    run("cc", "-shared", "-fPIC", "-nostdlib", "-Wl,--no-as-needed", "-Wl,-rpath," + "X"*512,
        "-x", "c", "-", "-L" + str(good), "-lshrink-audit", "-o", original,
        input=b"extern int selected(void); int call(void) { return selected(); }")
    assert run(cpp, "--print-needed", original).stdout == os.fsencode(lib) + b"\n"

    def call(file):
        p = run(sys.executable, "-c", "import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).call())", file, check=False)
        if p.returncode:
            assert p.returncode == 1 and os.fsencode(lib) in p.stderr, p.stderr
            return None
        return int(p.stdout)

    def compare(label, path, prefixes, initial, upstream, editor):
        run(cpp, "--set-rpath", path, "--output", src, original)
        assert call(src) == initial and run(cpp, "--print-rpath", src).stdout == path+b"\n", label
        options = [] if prefixes is None else ["--allowed-rpath-prefixes", prefixes]
        for tool, expected in ((cpp, upstream), (lean, editor)):
            out.write_bytes(b"previous publication")
            cmd = run(tool, "--shrink-rpath", *options, "--output", out, src, check=False)
            if expected is None:
                assert cmd.returncode == 1 and out.read_bytes() == b"previous publication", (label, tool, cmd.stderr)
            else:
                assert cmd.returncode == 0, (label, tool, cmd.stderr)
                observed = run(cpp, "--print-rpath", out).stdout[:-1], call(out)
                assert observed == expected, (label, tool, observed, expected)
        print(label, initial, upstream, editor)

    g, m, x, bad = map(os.fsencode, (good, missing, raw, wrong))
    empty = (b"", None)
    compare("empty", b"", None, None, empty, empty)
    for p in (b":", b"::", b"abc::"):
        compare("empty positions", p, None, 31, (b"abc", None) if p.startswith(b"abc") else empty, (p, 31))
    compare("trailing", g+b":", None, 79, (g, 79), (g+b":", 79))
    compare("leading", b":"+g, None, 31, (g, 79), (b":"+g, 31))
    compare("middle", m+b"::"+g+b":", None, 31, (g, 79), (b":"+g+b":", 31))
    compare("zero prefix bytes", b"::", b"", 31, empty, (b"::", 31))
    compare("one empty prefix", b"::", b":", 31, empty, empty)
    for prefix, result in [(x[:-3], (x, 91)), (x+b"/", empty), (b"/other:", empty), (b"/other::", (x, 91))]:
        compare("literal prefix", x, prefix, 91, result, result)
    if platform.machine() == "aarch64":
        provider(wrong, 51, "-mabi=ilp32")
        header = run("readelf", "-h", wrong/lib).stdout
        assert b"ELF32" in header and b"AArch64" in header
        compare("actual same-machine ELF32", bad+b":"+g, None, 79, (bad, None), (g, 79))
    for size in (0, 10, 52):
        (wrong/lib).write_bytes(b"!"*size)
        compare("malformed first", bad+b":"+g, None, None, None, None)
        compare("malformed after ENOENT", m+b":"+bad+b":"+g, None, None, (g, 79), None)
        compare("malformed after winner", g+b":"+bad, None, 79, (g, 79), (g, 79))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="patchelf built from 2b4b49d36")
    parser.add_argument("editor", type=Path, help="broader Lean editor with unrestricted first-provider preservation")
    args = parser.parse_args()
    for f in [args.upstream, args.editor]:
        print(f, hashlib.sha256(f.read_bytes()).hexdigest())
    with TemporaryDirectory(prefix="elf-shrink-") as tmp:
        replay(Path(tmp), args.upstream.resolve(), args.editor.resolve())
