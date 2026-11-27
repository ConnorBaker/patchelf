"""Recreate the strict-shorter GNU inputs and exercise the unchanged-width inverse."""
import os
from pathlib import Path
import runpy
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
LIB = Path(".lake/build/lib/lean")


def replay(work):
    env = dict(os.environ)
    batteries = Path(env.get("BATTERIES", Path.home() / "Packages/mathlib4/.lake/packages/batteries"))
    env["LEAN_PATH"] = os.pathsep.join(map(str, (work, batteries / LIB, ROOT / "theory" / LIB, ROOT / "editor" / LIB)))

    def run(*cmd):
        result = subprocess.run(cmd, cwd=work, env=env, text=True, stdout=subprocess.PIPE)
        if result.returncode:
            raise RuntimeError(f"{cmd}\n{result.stdout}")
        return result.stdout

    for module in ["Retained", "Source"]:
        run("lean", "-DwarningAsError=true", "-R", HERE, "-o", work / (module + ".olean"), HERE / (module + ".lean"))
    runpy.run_path(str(HERE.parent / "replay.py"))["cases"](work)

    def check(src, path):
        dst = work / (src + ".out")
        print(src, run("lean", "--run", HERE / "Check.lean", src, path, dst).strip())
        return dst

    for src in ("guest", "same-blocked", "alias", "alias-blocked"):
        check(src, "/bin/x")

    # Old counted name and kernel name agree at distinct original extents.
    src = bytearray((work / "guest").read_bytes())
    shoff = struct.unpack_from("<Q", src, 40)[0]
    struct.pack_into("<Q", src, shoff + 64 + 32, 9)
    src[456:465] = b"/oldpath\0"
    (work / "unequal").write_bytes(src)
    check("unequal", "/bin/x")

    old = "former-gnu-interpreter-" + "a" * 34
    for name in (old, "newld"):
        (work / name).symlink_to("/lib/ld-linux-aarch64.so.1")
    run("cc", "-no-pie", "-Wl,--dynamic-linker=./" + old, HERE / "guest.c", "-o", "native")
    original = run("./native")
    dst = check("native", "./newld")
    broad = work / "native.out.old"
    for path in (dst, broad):
        path.chmod(0o700)
    assert run(dst) == original and run(broad) == "8\n"
    (work / "newld").unlink()
    try:
        run(dst)
    except FileNotFoundError:
        pass
    else:
        raise AssertionError("withdrew new interpreter but edited file started")
    assert run("./native") == original
    print("actual process width original/derived/broad", original.strip(), original.strip(), "8")

    official = sorted((ROOT / "tests/no-rpath-prebuild").glob("no-rpath-*"))
    if len(official) != 16:
        raise AssertionError(f"expected the 16 original upstream binaries, got {len(official)}")
    print(run("lean", "--run", HERE / "Check.lean", "official", *official).strip())


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(tmp))
