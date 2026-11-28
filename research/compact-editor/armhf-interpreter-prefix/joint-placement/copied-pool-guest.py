"""Run an original string-table byte subscriber through the ordinary singleton and joint editors."""
import argparse
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
roles = runpy.run_path(str(here / "role-reading.py"))
path, interp = (roles["roles"][k] for k in ("path", "interp"))
pool, width = 936, 133
wire = interp.encode() + b"\0"


def guest(dest, offset):
    src = bytearray(roles["stock"].read_bytes())
    assert src[pool:pool+17] == b"\0__libc_csu_init\0"
    # MIPSel o32 main: load the byte at virtual 0x400000+offset into the return register.
    words = (0x3C080040, 0x91020000 | offset, 0, 0x03E00008, 0)
    struct.pack_into("<5I", src, 0x510, *words)
    dest.write_bytes(src)


def repeat(src, dest, trial, upstream):
    sentinel = b"preserve on refusal"
    for flags in ([], ["--print-interpreter", "--print-rpath", "--print-needed"]):
        args = [*flags, "--set-interpreter", interp, "--set-rpath", path, "--output", dest, src]
        dest.write_bytes(sentinel)
        failed = subprocess.run([trial, *args], capture_output=True)
        assert failed.returncode != 0 and dest.read_bytes() == sentinel
        assert failed.stdout.splitlines() == ([interp.encode()] if flags else [])
        accepted = subprocess.run([upstream, *args], capture_output=True, check=True)
        assert dest.read_bytes() == src.read_bytes()
        assert accepted.stdout.splitlines() == ([interp.encode(), path.encode(), b"libc.so.6"] if flags else [])


def check(work, lean, selected, trial, kit, upstream):
    run, env = roles["build_readers"](work, lean)
    query = [lean, "-DwarningAsError=true", "--run", here / "RoleReadCheck.lean"]
    guestlib = work / "root/lib"
    private = work / "root/foo"
    guestlib.mkdir(parents=True)
    private.mkdir()
    shutil.copy2(kit / "ld.so.1", guestlib)
    (guestlib / Path(interp).name).symlink_to("ld.so.1")
    shutil.copy2(kit / "libc.so.6", private)
    guest(work / "first", pool)
    guest(work / "adjacent", pool + len(wire))
    for name, offset, length in [("one", pool, 1), ("full", pool, width), ("neighbor", pool + len(wire), 1)]:
        roles["inputs"]["declared_object"](work / "first", work / name, offset, length)

    for name, expected, start in [("first", 0, 0), ("adjacent", 95, 0), ("one", 0, 1),
                                  ("full", 0, None), ("neighbor", 0, 0)]:
        src = work / name
        single, copied, separate = (work / (name + ext) for ext in (".single", ".copied", ".separate"))
        run(selected, "--set-rpath", path, "--output", single, src)
        run(*query, "emit-pair", src, separate, env=env)
        run(*query, "fresh", src, separate, interp, env=env)
        original_pool = src.read_bytes()[pool:pool+width]
        assert separate.read_bytes()[pool:pool+width] == original_pool
        copied.write_bytes(b"preserve on refusal")
        cmd = [trial, "--set-interpreter", interp, "--set-rpath", path, "--output", copied, src]
        result = subprocess.run(cmd, cwd=work, capture_output=True)
        readings = [(src, expected), (single, expected), (separate, expected)]
        if start is None:
            assert result.returncode != 0 and copied.read_bytes() == b"preserve on refusal", result
        else:
            assert result.returncode == 0, result
            assert copied.read_bytes()[pool:pool+width].find(wire) == start
            run(*query, "fresh", src, copied, interp, env=env)
            readings.append((copied, 47 if name in ("first", "neighbor") else expected))
        for file, value in readings:
            file.chmod(0o755)
            search = ["-E", "LD_LIBRARY_PATH=/foo"] if file == src else []
            for bind in ([], ["-E", "LD_BIND_NOW=1"]):
                result = subprocess.run([kit / "qemu-mipsel", "-L", guestlib.parent, "-U", "LD_LIBRARY_PATH",
                                         "-U", "LD_BIND_NOW", *search, *bind, file], capture_output=True, timeout=15)
                assert (result.returncode, result.stdout, result.stderr) == (value, b"", b""), (file, result)
        print(name, [(f.suffix or "original", n) for f, n in readings], "wire offset", start)
        if name == "first" and upstream is not None:
            for file in (copied, separate):
                repeat(file, work / "repeated", trial, upstream)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--selected", type=Path, default=roles["root"] / "theory/.lake/build/bin/patchelf-theory")
    parser.add_argument("--trial", type=Path, required=True)
    parser.add_argument("--upstream", type=Path, help="pinned upstream executable for the repeated command")
    parser.add_argument("--mipsel-runtime", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-pool-guest-") as temp:
        check(Path(temp), args.lean, args.selected.resolve(), args.trial.resolve(), args.mipsel_runtime.resolve(),
              args.upstream.resolve() if args.upstream else None)
