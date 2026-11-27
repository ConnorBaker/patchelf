"""Replay the unselected row-write patch on the two 124-byte independent-extents witnesses."""
from pathlib import Path
import os
import runpy
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
compiler = runpy.run_path(str(HERE / "replay-build.py"))
extent = runpy.run_path(str(HERE / "independent-extents.py"))
place = runpy.run_path(str(HERE / "directory-alias-path.py"))["place"]


def fixtures(before, after, work):
    list(extent["directory_aliases"](before, after, work))
    src = before.read_bytes()
    for n in [0, 8, 48]:
        (work/f"alias{n}.so").write_bytes(place(src, n))
    sh, stride, rows = extent["package"]["sections"](src)
    named, *_ = extent["shared"]["bindings"](src)
    labels = rows[struct.unpack_from("<H", src, 62)[0]]
    pool = src[labels[4]:labels[4]+labels[5]]
    text = sh + next(i for i, r in enumerate(rows) if pool[r[0]:pool.index(0, r[0])] == b".text")*stride
    for flag, target in [(1, 1), (1, 0), (0, 1)]:
        sample = bytearray(src)
        flags = struct.unpack_from("<Q", sample, text+8)[0]
        struct.pack_into("<Q", sample, text+8, flags | 64 if flag else flags & ~64)
        struct.pack_into("<I", sample, text+44, rows.index(named) if target else 0)
        (work/f"foreigntarget{flag}{target}.so").write_bytes(sample)


def replay(before, after, work):
    isolated = work/"patched"
    base = work/"base"
    isolated.mkdir()
    base.mkdir()
    for n in ["CarrierSource", "IndependentFile", "DedicatedPathRoots", "CarrierPathRoots"]:
        shutil.copy(HERE/f"{n}.lean", isolated)
    subprocess.run(["git", "apply", "-p3", HERE/"row-table.patch"], cwd=isolated, check=True)
    fixtures(before, after, work)
    entries = ["IndependentFile", "IndependentPath", "IndependentPathSuccess", "IndependentSet"]
    env = compiler["environment"](base)
    compiler["build"](base, env, [HERE/f"{entry}.lean" for entry in entries])
    changed = dict(env, LEAN_PATH=str(isolated)+os.pathsep+env["LEAN_PATH"])
    for n in ["RowTable", "CarrierSource", "DedicatedPathRoots", "CarrierPathRoots", *entries]:
        root = isolated if (isolated/f"{n}.lean").exists() else HERE
        subprocess.run(["lean", "-DwarningAsError=true", f"--root={root}", "-o", isolated/f"{n}.olean",
                        root/f"{n}.lean"], env=changed, check=True)
    for mode, settings in [("whole", env), ("rows", changed)]:
        subprocess.run(["lean", "--run", isolated/"RowTableCheck.lean", work, mode], env=settings, check=True)
    for sample in ["apart", "alias0"]:
        for operation in ["path", "remove"]:
            assert (work/f"{sample}.whole-{operation}").read_bytes() == (work/f"{sample}.rows-{operation}").read_bytes()
    subprocess.run(["leanchecker", "--fresh", "IndependentPathSuccess"], env=changed, check=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-row-table-") as temp:
        replay(*(Path(x).resolve() for x in sys.argv[1:]), Path(temp))
