"""Reopen the MIPSel singleton, joint and transferred representations at the same roles."""
import argparse
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
roles = runpy.run_path(str(here / "section-role.py"))
inputs = runpy.run_path(str(here / "interpreter-after-pool.py"))
root, stock = roles["ROOT"], roles["stock"]


def build_readers(work, lean):
    def run(*argv, **kwargs):
        subprocess.run(argv, check=True, cwd=work, **kwargs)

    # Use the previously certified last-PT_INTERP C-string reader, including split mappings.
    lib = work / "lib"
    editor_lib = root / "editor/.lake/build/lib/lean"
    (lib / "Editor").mkdir(parents=True)
    for entry in (editor_lib / "Editor").iterdir():
        if not entry.name.startswith("Interpreter."):
            (lib / "Editor" / entry.name).symlink_to(entry)
    overlay = work / "editor/Editor/Interpreter.lean"
    overlay.parent.mkdir(parents=True)
    shutil.copyfile(root / "editor/Editor/Interpreter.lean", overlay)
    with (here / "registered-name/reader.patch").open("rb") as patch:
        run("patch", "-sp1", stdin=patch)
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, [lib, root/"theory/.lake/build/lib/lean", editor_lib]))}
    for module in ["Editor/Interpreter", "ElfPairExtent", "RoleRead", "RegisteredWire"]:
        src = overlay if module == "Editor/Interpreter" else work / (module + ".lean")
        if src != overlay:
            shutil.copyfile(here / src.name, src)
        run(lean, "-DwarningAsError=true", "-o", lib/(module + ".olean"), src, env=env)

    return run, env


def check(work, lean, selected, upstream=None):
    run, env = build_readers(work, lean)
    roles["build_assignment"](lean, work, env, work/"lib")
    shutil.copyfile(stock, work/"stock")
    inputs["declared_object"](stock, work/"word", 100, 4)
    (work/"roles").write_bytes(roles["source"]())
    checker = [lean, "-DwarningAsError=true", "--run", here/"RoleReadCheck.lean"]
    run(*checker, "emit", env=env)
    transferred = roles["transfer"]((work/"roles").read_bytes(), (work/"roles.pair").read_bytes())
    (work/"transferred").write_bytes(transferred)
    assert struct.unpack_from("<I", transferred, 92) == (0x4020aa,)
    struct.pack_into("<I", transferred, 92, 0x400154)
    (work/"mapped-alias").write_bytes(transferred)
    assert struct.unpack_from("<I", (work/"word.pair").read_bytes(), 28) == (8204,)

    src = bytearray(stock.read_bytes())
    assert struct.unpack_from("<I", src, 92) == (0x400154,) and src[484:488] == bytes([168,3,64,0])
    struct.pack_into("<I", src, 92, 0x4001e4)
    (work/"old-registered").write_bytes(src)
    section, _ = roles["headings"](src)
    struct.pack_into("<I", src, section + 40 + 20, 4)
    src[340:344] = src[484:488]
    (work/"agree-registered").write_bytes(src)
    for name in ["stock", "old-registered", "agree-registered"]:
        dest = "fixed" if name == "stock" else name + ".set"
        run(selected, "--set-rpath", roles["path"], "--output", dest, name)
    run(*checker, env=env)

    counted = bytearray(stock.read_bytes())
    table, _ = roles["headings"](counted)
    struct.pack_into("<I", counted, table+44, 7)
    counted[352] = 0xf1
    (work/"counted").write_bytes(counted)
    if upstream is None:
        import sys
        sys.path.insert(0, str(root/"theory/tests"))
        from needed_version import upstream as build_upstream
        (work/"ref").mkdir()
        upstream = build_upstream(work/"ref")
    from hashlib import sha256
    split = "4598056b151a19a6fae18bad22cbddaf44b200872e14edab0f1446cdd9c5a06b"
    shared = "08661eecf2aebc6d49d54f268e2c8447ef10b8c24c1e2411047c6091d280c212"
    size = len((work/"roles.pair").read_bytes())
    _, rows = roles["headings"]((work/"roles").read_bytes())
    room = -size%4+(len(rows)+1)*40
    invoke = [lean, "-DwarningAsError=true", "--run", here/"SectionAssignmentCheck.lean"]
    for src, name, budget, field, digest in [
            ("roles", roles["interp"], room, "-", split), ("roles", roles["interp"], room-1, "-", None),
            ("roles", roles["interp"], room, "6270", None), ("roles", roles["interp"], room, "6271", split),
            ("counted", "/lib/ld.so.1", 0, "-", shared)]:
        dest = work/(src+"-"+field+"-"+str(budget))
        result = subprocess.run([*invoke, src, dest, roles["path"], name, str(budget), field], env=env, cwd=work,
                                capture_output=True)
        if digest is None:
            assert result.returncode != 0 and b"assignment refused" in result.stderr and not dest.exists(), result
            continue
        assert result.returncode == 0 and sha256(dest.read_bytes()).hexdigest() == digest, result
        run(*checker, "fresh", src, dest, name, env=env)
        if field == "-":
            successor = str(dest)+".renamed"
            run(upstream, "--replace-needed", "libc.so.6", "libc-priv.so.6", "--output", successor, dest)
            assert roles["run"](upstream, "--print-interpreter", "--print-rpath", "--print-needed",
                                successor).splitlines() == [name.encode(), roles["path"].encode(), b"libc-priv.so.6"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--selected", type=Path, default=root/"theory/.lake/build/bin/patchelf-theory")
    parser.add_argument("--upstream", type=Path, help="optional pinned 2b4b49d36 native")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-role-read-") as directory:
        check(Path(directory), args.lean, args.selected.resolve(), args.upstream.resolve() if args.upstream else None)
