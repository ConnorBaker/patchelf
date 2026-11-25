"""Check the first-provider meaning of SHRINK against the full resolution descriptor."""

import os
import runpy
import shutil
import subprocess as sp
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def run(*args, **kw):
    return sp.run(args, check=True, capture_output=True, **kw).stdout


def compare(work, selected, candidate, root):
    checks = runpy.run_path(str(root / "editor/tests/resolution_note.py"))
    first, later = work / "first", work / "later"
    first.mkdir()
    later.mkdir()
    lib = "libselection.so"
    version = work / "selection.map"
    version.write_text("SELECT_1 { global: package_version; local: *; };\n")
    for d, value in [(first, 31), (later, 79)]:
        run(
            "cc",
            "-fuse-ld=bfd",
            "-fPIC",
            "-shared",
            "-nostdlib",
            "-x",
            "c",
            "-",
            f"-Wl,--version-script={version}",
            f"-Wl,-soname,{lib}",
            "-o",
            d / lib,
            input=f"int package_version(void) {{ return {value}; }}".encode(),
        )
    orig = work / "client"
    run(
        "cc",
        "-fuse-ld=bfd",
        "-fPIE",
        "-pie",
        "-x",
        "c",
        "-",
        "-x",
        "none",
        first / lib,
        "-ldl",
        "-Wl,--emit-relocs",
        f"-Wl,-rpath,{first}:{later}",
        "-o",
        orig,
        input=checks["MAIN"].encode(),
    )
    assert b"SELECT_1" in run("readelf", "-VW", orig)

    def report(tool, available):
        cache = work / "cache"
        shrunk = work / "shrunk"
        run(tool, "--build-resolution-cache", "--output", cache, orig)
        cache.chmod(0o755)
        lines = run(cache).splitlines()
        desc = bytes.fromhex(lines[0].split()[1].decode())
        assert lines[1] == b"provider 31"
        expect = (
            os.fsencode(lib)
            + b"\0="
            + os.fsencode(first / lib)
            + (b":=" + os.fsencode(later / lib) if available else b"")
            + b"\0\0"
        )
        assert desc == expect, (desc, expect)
        r = sp.run(
            [tool, "--shrink-rpath", "--output", shrunk, orig],
            env=dict(os.environ, PATCHELF_DEBUG="1"),
            capture_output=True,
            check=True,
        )
        shrunk.chmod(0o755)
        assert run(tool, "--print-rpath", shrunk) == os.fsencode(first) + b"\n"
        assert run(shrunk) == b"provider 31\n"
        return cache.read_bytes(), shrunk.read_bytes(), r.stdout, r.stderr

    for available in [True, False]:
        if not available:
            (later / lib).unlink()
        a = report(selected, available)
        b = report(candidate, available)
        assert a == b
        print("later", available, "provider 31, same files and trace", flush=True)
    for tool in (selected, candidate):
        changing = work / "changing"
        if changing.exists():
            shutil.rmtree(changing)
        run(
            sys.executable,
            "-B",
            root / "research/compact-editor/raw-provider/nix-fixup/multiple/vary.py",
            work,
            tool,
        )
        print(tool.name, "changing providers: both retained, bzip2 round trip", flush=True)


def long_path(work, editors):
    from statistics import median

    original, response, output = (work / f for f in ("original", "link.rsp", "edited"))
    for keep in (b":".join([b"."] * 32768), b"a" * (2**21)):
        response.write_bytes(b"-rpath " + keep + b":/no-such-directory")
        run(
            "cc",
            "-fuse-ld=bfd",
            "-x",
            "c",
            "-",
            "-Wl,@" + str(response),
            "-o",
            original,
            input=b"int main(void) { return 0; }",
        )
        for editor in editors:
            measures = []
            for _ in range(5):
                r = sp.run(
                    [
                        "/usr/bin/time",
                        "-f",
                        "%e %M",
                        editor,
                        "--shrink-rpath",
                        "--output",
                        output,
                        original,
                    ],
                    check=True,
                    capture_output=True,
                )
                measures.append([float(v) for v in r.stderr.split()])
            assert run(editor, "--print-rpath", output) == keep + b"\n"
            print(
                editor,
                len(keep),
                "median seconds, KiB",
                *(median(m[i] for m in measures) for i in (0, 1)),
            )


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[6]
    with TemporaryDirectory(prefix="patchelf-search-visit-") as scratch:
        work = Path(scratch)
        if sys.argv[1] == "--long":
            long_path(work, [Path(arg).resolve(strict=True) for arg in sys.argv[2:]])
        else:
            compare(work, *(Path(arg).resolve(strict=True) for arg in sys.argv[1:]), root)
