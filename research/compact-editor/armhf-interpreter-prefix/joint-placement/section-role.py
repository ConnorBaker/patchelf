"""Distinguish a declared ELF section's two roles on the upstream MIPSel executable."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import resource
import runpy
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
fixture = runpy.run_path(str(HERE / "paired-extents.py"))
ROOT = fixture["ROOT"]
path, interp = (fixture[k].decode() for k in ("RUNPATH", "INTERP"))
stock = ROOT / "tests/no-rpath-prebuild/no-rpath-mipsel"


def run(*args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, **kwargs).stdout


def headings(data):
    start, = struct.unpack_from("<I", data, 32)
    width, n = struct.unpack_from("<HH", data, 46)
    assert width == 40
    return start, [data[start+i*width:start+(i+1)*width] for i in range(n)]


def source():
    data = bytearray(stock.read_bytes())
    start, rows = headings(data)
    at = start + 40  # The official .interp section has ordinal one.
    assert struct.unpack_from("<I", rows[1], 4) == (1,)
    off = struct.unpack_from("<I", rows[1], 16)[0]
    ph, = [p for p, row in fixture["programs"](data, "<")[1] if row[0] == 3]
    assert off == 0x154 and data[off:off+13] == b"/lib/ld.so.1\0"
    struct.pack_into("<I", data, at+4, 7)
    struct.pack_into("<I", data, at+20, 16)
    struct.pack_into("<I", data, at+32, 4)
    struct.pack_into("<II", data, ph+16, 16, 16)
    data[off:off+16] = struct.pack("<4I", 1, 0, 1, 0)
    return data


def transfer(src, pair):
    """One witness. Give the old NOTE its own header and keep other original ordinals."""
    data = bytearray(pair)
    old = headings(src)[1][1]
    _, rows = headings(data)
    named = rows[1]
    assert struct.unpack_from("<I", named, 4) == (7,)
    index = len(rows)
    struct.pack_into("<I", named, 4, 1)
    rows[1] = bytearray(old)
    struct.pack_into("<I", rows[1], 0, 0)
    rows.append(named)
    for row in rows:
        if struct.unpack_from("<I", row, 4)[0] not in (2, 11):
            continue
        pos, size = struct.unpack_from("<II", row, 16)
        width, = struct.unpack_from("<I", row, 36)
        for symbol in range(pos, pos+size, width):
            if struct.unpack_from("<H", data, symbol+14) == (1,):
                struct.pack_into("<H", data, symbol+14, index)
    data.extend(bytes(-len(data)%4))
    struct.pack_into("<I", data, 32, len(data))
    struct.pack_into("<H", data, 48, len(rows))
    return data + b"".join(rows)


def build_assignment(lean, work, env, lib):
    for module in ["ElfPairExtentProof", "CarrierEvaluation", "SectionAssignment", "SectionPublication"]:
        src = (ROOT/"research/production-resolution-cache" if module == "CarrierEvaluation" else HERE)/(module+".lean")
        shutil.copyfile(src, work/src.name)
        run(lean, "-DwarningAsError=true", "-o", lib/(module+".olean"), src.name, cwd=work, env=env)


def check(work, args):
    src, pair, extra, fixed, reordered, changed = [work/n for n in
        ("original", "paired", "transferred", "singleton", "reordered", "changed-note")]
    src.write_bytes(source())
    assert b"NT_VERSION (version)" in run("readelf", "-nW", src)
    run(args.selected, "--set-rpath", path, "--output", fixed, stock)
    data = bytearray(fixed.read_bytes())
    rows = fixture["programs"](data, "<")[1]
    a, b = (next(p for p, row in rows if row[0] == kind) for kind in (3, 0x70000000))
    data[a:a+32], data[b:b+32] = data[b:b+32], data[a:a+32]
    reordered.write_bytes(data)
    data = bytearray(fixed.read_bytes())
    note = next(row for _, row in rows if row[0] == 4)
    data[note[1]+note[4]-1] ^= 1
    changed.write_bytes(data)
    run(args.paired, "--set-interpreter", interp, "--set-rpath", path, "--output", pair, src)
    extra.write_bytes(transfer(src.read_bytes(), pair.read_bytes()))
    named = work/"named-carrier"
    shutil.copyfile(HERE/"ElfPairExtent.lean", work/"ElfPairExtent.lean")
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, [work, ROOT/"theory/.lake/build/lib/lean",
                                                              ROOT/"editor/.lake/build/lib/lean"]))}
    run(args.lean, "-DwarningAsError=true", "-o", "ElfPairExtent.olean", "ElfPairExtent.lean", cwd=work, env=env)
    build_assignment(args.lean, work, env, work)
    run(args.lean, "-DwarningAsError=true", "--run", HERE/"SectionAssignmentCheck.lean",
        src, named, path, interp, "4096", "-", cwd=work, env=env)
    data = bytearray(extra.read_bytes())
    original = src.read_bytes()
    original_rows = headings(original)[1]
    shstr, = struct.unpack_from("<H", original, 50)
    pos, size = struct.unpack_from("<II", original_rows[shstr], 16)
    pool = original[pos:pos+size]
    def spelling(i):
        return pool[i:pool.index(0, i)]
    keys = {spelling(struct.unpack_from("<I", row)[0]) for row in original_rows}
    index = next(i for i in range(size) if spelling(i) and spelling(i) not in keys)
    head, rows = headings(data)
    pos, size = struct.unpack_from("<II", rows[shstr], 16)
    assert pool == data[pos:pos+size]
    struct.pack_into("<I", data, head+40, index)
    print("Previously unused section name", index, spelling(index))
    assert named.read_bytes() == data  # Independent byte construction of this keyed transfer.
    assert sum(a != b for a,b in zip(data, extra.read_bytes())) == 1

    tool = args.upstream
    if tool is None:
        sys.path.insert(0, str(ROOT/"theory/tests"))
        from needed_version import upstream
        build = work/"reference"
        build.mkdir()
        tool = upstream(build)
    opts = ["--replace-needed", "libc.so.6", "libc-priv.so.6", "--output"]
    failed = subprocess.run([tool, *opts, work/"failed", extra], capture_output=True, cwd=work,
                            preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CORE, (0, 0)))
    assert failed.returncode == -6 and b"curOff == neededSpace" in failed.stderr, failed
    next_files = []
    for source_file in [src, pair, named]:
        dest = work/(source_file.name+"-next")
        run(tool, *opts, dest, source_file)
        assert run(tool, "--print-needed", dest) == b"libc-priv.so.6\n"
        dest.chmod(0o755)
        next_files.append(dest)
    print(run(args.lean, "-DwarningAsError=true", "--run", HERE/"DirectoryElection.lean",
              src, pair, extra, named, fixed, reordered, changed, *next_files, cwd=work, env=env).decode(), end="")
    guest = work/"guest"
    (guest/"lib").mkdir(parents=True)
    (guest/"foo").mkdir()
    shutil.copyfile(args.mipsel_libs/"ld.so.1", guest/interp.lstrip("/"))
    (guest/interp.lstrip("/")).chmod(0o755)
    shutil.copyfile(args.mipsel_libs/"libc.so.6", guest/"foo/libc.so.6")
    (work/chr(1)).symlink_to(guest/interp.lstrip("/"))
    for file, params in [(src, ["-E", "LD_LIBRARY_PATH=/foo"]), (pair, []), (extra, []), (named, [])]:
        file.chmod(0o755)
        assert run(args.qemu, "-L", guest, *params, file, cwd=work).strip() == b"Hello world"
        print(file.name, sha256(file.read_bytes()).hexdigest(), "Hello world")
    private = guest/"foo/libc-priv.so.6"
    for provider in (True, False):
        if provider:
            private.hardlink_to(guest/"foo/libc.so.6")
        else:
            private.unlink()
        for n, file in enumerate(next_files):
            params = ["-E", "LD_LIBRARY_PATH=/foo"] if n == 0 else []
            for mode in ([], ["-E", "LD_BIND_NOW=1"]):
                r = subprocess.run([args.qemu, "-L", guest, *params, *mode, file], capture_output=True, cwd=work)
                if provider:
                    assert r.returncode == 0 and r.stdout.strip() == b"Hello world", r
                else:
                    assert r.returncode == 127 and b"libc-priv.so.6" in r.stderr, r
    print("Three successful renames run with their named provider and exit 127 without it, lazy and eager.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selected", type=Path, default=ROOT/"theory/.lake/build/bin/patchelf-theory")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--upstream", type=Path, help="assertion-enabled upstream 2b4b49d36; defaults to building it")
    for flag in ("paired", "qemu", "mipsel-libs"):
        parser.add_argument("--"+flag, type=Path, required=True)
    opts = parser.parse_args()
    opts.qemu = opts.qemu.resolve()
    if opts.upstream is not None:
        opts.upstream = opts.upstream.resolve()
    with TemporaryDirectory(prefix="elf-section-role-") as tmp:
        check(Path(tmp), opts)
