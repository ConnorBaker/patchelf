"""Reopen the MIPSel singleton, joint and transferred representations at the same roles."""
import argparse
from hashlib import sha256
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


def interpreter_windows(file):
    data = file.read_bytes()
    _, sections = roles["headings"](data)
    names, = struct.unpack_from("<H", data, 50)
    start, size = struct.unpack_from("<II", sections[names], 16)
    strings = data[start:start+size]
    named = []
    for section in sections:
        key, = struct.unpack_from("<I", section)
        if strings[key:strings.index(0, key)] == b".interp":
            named.append(struct.unpack_from("<II", section, 16))
    section, = named
    _, programs = roles["fixture"]["programs"](data, "<")
    first = next(row for _, row in programs if row[0] == 3)
    return section, (first[1], first[4]), data[first[1]+first[4]-1]


def check_guests(work, runtime, renamed):
    guest = work / "before-move"
    for sub in ("lib", "foo"):
        (guest/sub).mkdir(parents=True)
    shutil.copy2(runtime/"ld.so.1", guest/"lib/ld.so.1")
    (guest/roles["interp"].lstrip("/")).symlink_to("ld.so.1")
    shutil.copy2(runtime/"libc.so.6", guest/"foo/libc.so.6")
    guest.rename(work/"after-move")
    guest = work/"after-move"
    private = guest/"foo/libc-priv.so.6"
    for installed in (True, False):
        if installed:
            private.hardlink_to(guest/"foo/libc.so.6")
        else:
            private.unlink()
        for original, successor, launches in renamed:
            private_status = 0 if installed else 127
            successor_status = private_status if launches else 255
            for file, status in ((original, 0), (successor, successor_status)):
                file.chmod(0o755)
                for mode in ([], ["-E", "LD_BIND_NOW=1"]):
                    result = subprocess.run([runtime/"qemu-mipsel", "-L", guest, "-U", "LD_LIBRARY_PATH",
                                             "-U", "LD_BIND_NOW", *mode, file], cwd=work,
                                            capture_output=True, timeout=15)
                    assert result.returncode == status, (file.name, result)
                    if status == 0:
                        assert result.stdout.strip() == b"Hello world", result
                    else:
                        why = b"Invalid PT_INTERP entry" if status == 255 else b"libc-priv.so.6"
                        assert why in result.stderr, result


def check(work, lean, selected, upstream=None, runtime=None):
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
    counted[352] = 0
    (work/"zero").write_bytes(counted)
    if upstream is None:
        import sys
        sys.path.insert(0, str(root/"theory/tests"))
        from needed_version import upstream as build_upstream
        (work/"ref").mkdir()
        upstream = build_upstream(work/"ref")
    split = "4598056b151a19a6fae18bad22cbddaf44b200872e14edab0f1446cdd9c5a06b"
    shared = "08661eecf2aebc6d49d54f268e2c8447ef10b8c24c1e2411047c6091d280c212"
    split_for_kernel = "a00be7204e24ba3fe20dca3befb77f8cd28de23e5928765a3a351aa1c862f5bf"
    zero_shared = "e9d3eadc732d0f9b39e714cf3161020418b6cdc5718aa0d0854c6a512be27049"
    size = len((work/"roles.pair").read_bytes())
    _, rows = roles["headings"]((work/"roles").read_bytes())
    room = -size%4+(len(rows)+1)*40
    invoke = [lean, "-DwarningAsError=true", "--run", here/"SectionAssignmentCheck.lean"]
    renamed = []
    for src, name, budget, field, future, digest in [
            ("roles", roles["interp"], room, "-", False, split), ("roles", roles["interp"], room-1, "-", False, None),
            ("roles", roles["interp"], room, "6270", False, None), ("roles", roles["interp"], room, "6271", False, split),
            ("counted", "/lib/ld.so.1", 0, "-", False, shared), ("counted", "/lib/ld.so.1", 1762, "-", True, None),
            ("counted", "/lib/ld.so.1", 1763, "-", True, split_for_kernel),
            ("zero", "/lib/ld.so.1", 0, "-", True, zero_shared)]:
        dest = work/f"{src}-{field}-{budget}-{int(future)}"
        scope = ["kernel"] if future else []
        result = subprocess.run([*invoke, src, dest, roles["path"], name, str(budget), field, *scope], env=env, cwd=work,
                                capture_output=True)
        if digest is None:
            assert result.returncode != 0 and b"assignment refused" in result.stderr and not dest.exists(), result
            continue
        assert result.returncode == 0 and sha256(dest.read_bytes()).hexdigest() == digest, result
        run(*checker, "fresh", src, dest, name, env=env)
        if field == "-":
            successor = dest.with_suffix(".renamed")
            run(upstream, "--replace-needed", "libc.so.6", "libc-priv.so.6", "--output", successor, dest)
            assert roles["run"](upstream, "--print-interpreter", "--print-rpath", "--print-needed",
                                successor).splitlines() == [name.encode(), roles["path"].encode(), b"libc-priv.so.6"]
            launches = digest != shared
            run(*checker, "kernel", successor, name if launches else "-", env=env)
            if src in ("counted", "zero"):
                named, kernel, end = interpreter_windows(successor)
                assert named == kernel and end == (0 if launches else 0xf1)
                print(f"{dest.name}: renamed .interp and PT_INTERP at {kernel}, final byte {end:#04x}")
            renamed.append((dest, successor, launches))
    if runtime is not None:
        check_guests(work, runtime, renamed)
        print("Both immediate and rebound section readings checked through upstream REPLACE and guest startup.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--selected", type=Path, default=root/"theory/.lake/build/bin/patchelf-theory")
    parser.add_argument("--upstream", type=Path, help="optional pinned 2b4b49d36 native")
    parser.add_argument("--mipsel-runtime", type=Path, help="directory with qemu-mipsel, ld.so.1 and libc.so.6")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-role-read-") as directory:
        check(Path(directory), args.lean, args.selected.resolve(),
              args.upstream.resolve() if args.upstream else None,
              args.mipsel_runtime.resolve() if args.mipsel_runtime else None)
