"""Distinguish the counted interpreter file, glibc name and original-address reads."""
import argparse
import errno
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
MIPS = HERE.parents[1] / "mips-linkage"
sys.path.insert(0, str(MIPS))
from replay import run

stock = HERE.parents[3] / "tests/no-rpath-prebuild"
table = runpy.run_path(str(HERE / "symbol-relocations.py"))["table"]
reader = runpy.run_path(str(MIPS / "resident-path.py"))["reader"]
path = "/foo:/bar:/xxxxxxxxxxxxxxx"
interp = "/gnu-o32-guest/lib/ld.so.1"


def native(work):
    page = os.sysconf("SC_PAGESIZE")
    name = b"/wire/mapped-guest-loader.so\0"
    address = 0x500000 + page - len(name)
    file = work / "native"
    run("cc", "-no-pie", f"-Wl,--section-start=.wire={address:#x}",
        "-o", file, HERE / "mapped-name.c")
    assert run(file)[0] == b"0 0\n"
    data, width, endian, _, _, _, sections = table(file)
    assert width == 8 and sections[".wire"][1][3] == address and data.count(name) == 1
    ph = struct.unpack_from(endian+"Q", data, 32)[0]
    stride, n = struct.unpack_from(endian+"HH", data, 54)
    rows = [(p, struct.unpack_from(endian+"II6Q", data, p)) for p in range(ph, ph+n*stride, stride)]
    (index, segment), = [(i, row) for i, row in rows if row[0] == 3]
    raw = data[segment[2]:segment[2]+segment[5]]
    assert raw[-1] == 0 and all(r[2]+r[5] <= len(data) for _, r in rows if r[0] == 1)
    for width, last, memory, error in [(269, 0, 13, None), (525, 0, 0, None), (4096, 0, 0, None),
                                      (269, 65, 13, errno.ENOEXEC), (4097, 0, 0, errno.ENOEXEC)]:
        body = bytearray(data + raw + b"x" * (width-len(raw)-1) + bytes([last]))
        struct.pack_into(endian+"II6Q", body, index, 3, 4, len(data), address, address, width, memory, 1)
        out = work/"native-extent"
        out.write_bytes(body)
        out.chmod(0o755)
        try:
            answer = subprocess.run([out], capture_output=True, check=True)
        except OSError as failure:
            assert failure.errno == error, failure
        else:
            assert error is None and answer.stdout == b"1 1\n", (width, answer)
    print("Real kernel and glibc: 269/13, 525/0, 4096/0; registered separate mapped name, next page absent.")


def both_objects(original, output, endian, typed):
    reader(original, output, endian, 100, (100, 4), typed)
    b, _, _, _, _, _, sections = table(output)
    b = bytearray(b)
    sym = sections[".symtab"][1]
    cell = sym[4] + 75*sym[9]
    assert struct.unpack_from(endian+"H", b, cell+14)[0] == 0xfff1
    struct.pack_into(endian+"IIB", b, cell+4, 0x40001c, 4, 0x11 if typed else 0x10)
    # main returns 1 iff the words at the two original addresses still equal 13 and 52.
    ops = [0x3c080040, 0x8d090064, 0x8d02001c, 0x3929000d, 0x38420034,
           0x00491025, 0x2c420001, 0x03e00008, 0]
    struct.pack_into(endian+"9I", b, 0x510, *ops)
    output.write_bytes(b)


def guest(args, work, arch, endian):
    root = work/arch
    lib = args.guests/"usr"/(arch+"-linux-gnu")/"lib"
    for spelling, actual in [("/lib/ld.so.1","ld.so.1"),(interp,"ld.so.1"),("/foo/libc.so.6","libc.so.6")]:
        dst = root/spelling.lstrip("/")
        dst.parent.mkdir(exist_ok=True, parents=True)
        shutil.copy2(lib/actual, dst)
    qemu = [args.guests/"usr/bin"/("qemu-"+arch), "-L", root]
    def live(f, expected, source=False, hello=False):
        for eager in [[], ["-E","LD_BIND_NOW=1"]]:
            output, err = run(*qemu, *eager, *(["-E","LD_LIBRARY_PATH=/foo"] if source else []), f, rc=expected)
            if hello:
                assert output == b"Hello world\n"
            if expected == 255:
                assert b"Error mapping file: Invalid argument" in err
    def geometry(f):
        b, _, _, _, _, _, sections = table(f)
        ph = struct.unpack_from(endian+"I",b,28)[0]
        stride, n = struct.unpack_from(endian+"HH",b,42)
        row, = [r for i in range(n) if (r := struct.unpack_from(endian+"8I",b,ph+i*stride))[0]==3]
        s = sections[".interp"][1]
        assert b[s[4]:s[4]+s[5]] == interp.encode()+b"\0" and s[5] == 27
        assert b[row[1]:row[1]+row[4]].split(b"\0",1)[0] == interp.encode()
        assert b[row[1]+row[4]-1] == 0
        return ph,row[4],row[5]

    original = stock/("no-rpath-"+arch)
    direct = root/"stock-direct-rename"
    run(args.reference,"--replace-needed","libc.so.6","libc.so.7","--output",direct,original)
    alias = root/"foo/libc.so.7"
    alias.symlink_to("libc.so.6")
    live(direct, 0 if endian=="<" else 255, source=True, hello=endian=="<")
    alias.unlink()
    live(direct, 127 if endian=="<" else 255, source=True)
    cmd = ["--page-size","4096","--set-interpreter",interp]
    low = 100 if endian == "<" else 103
    cases = [
        ("stock",0,(0,0),0), ("low",low,(low,1),13), ("payload",341,(340,13),108),
        ("word",low,(100,4),13), ("both",0,(0,0),1), ("untyped",0,(0,0),1)]
    if arch == "mipsel" and not args.fixed_only:
        cases.append(("aligned",0,(0,0),0))
    for kind, cell, span, before in cases:
        src = root/(kind+"-original")
        if kind == "stock":
            src = original
        elif kind == "aligned":
            runpy.run_path(str(HERE/"aligned-width.py"))["source"](src)
            src.chmod(0o755)
        elif kind in ["both","untyped"]:
            both_objects(original, src, endian, kind == "both")
        else:
            reader(original, src, endian, cell, span, True)
            if kind == "word" and not args.fixed_only:
                # Load the full original word; return 13 iff it still equals 13.
                b = bytearray(src.read_bytes())
                struct.pack_into(endian+"8I", b, 0x510, 0x3c080040, 0x8d020064, 0, 0x3842000d,
                                 0x2c420001, 0x00021023, 0x03e00008, 0x3042000d)
                src.write_bytes(b)
        hello = kind in ["stock","aligned"]
        live(src, before, True, hello)
        out, first, moved, renamed = [root/(kind+"-"+s) for s in ["joint","single","moved","renamed"]]
        run(args.previous, "--set-rpath", path, "--output", first, src, rc=1 if kind=="aligned" else 0)
        if first.exists():
            run(args.broader, *cmd, "--output", moved, first, rc=1 if kind=="both" else 0)
        if kind not in ["both","aligned"]:
            assert geometry(moved) == (131072,27,27)
            live(moved, 0 if kind=="untyped" else before, hello=hello)
        refused = kind=="both" or (args.fixed_only and kind=="word")
        for index, binary in enumerate(args.joint):
            target = out if index==0 else out.with_suffix(f".{index}")
            run(binary, *cmd, "--set-rpath", path, "--output", target, src, rc=int(refused))
            if refused:
                assert not target.exists()
            elif index:
                assert target.read_bytes() == out.read_bytes()
        if refused:
            assert moved.exists() == (kind=="word")
            continue
        directory = (src.stat().st_size+3)//4*4 if kind=="word" else 52
        assert geometry(out) == (directory,525 if kind in ["low","aligned"] else 27,13)
        if kind=="aligned":
            tail = table(out)[-1][".strtab"][1]
            assert tail[4] == 8608 and tail[8] == 16 and out.stat().st_size == 9194
        assert run(args.reference,"--print-interpreter","--print-rpath",out)[0].splitlines() == [interp.encode(),path.encode()]
        live(out, 0 if kind=="untyped" else before, hello=hello)
        run(args.reference,"--replace-needed","libc.so.6","libc.so.7","--output",renamed,out)
        assert run(args.reference,"--print-interpreter","--print-rpath","--print-needed",renamed)[0].splitlines() == [
            interp.encode(), path.encode(), b"libc.so.7"]
        alias = root/"foo/libc.so.7"
        alias.symlink_to("libc.so.6")
        live(renamed, 0 if endian=="<" else 255, hello=hello and endian=="<")
        alias.unlink()
        live(renamed, 127 if endian=="<" else 255)
    print(arch,"joint, movable, original words and payload, following rename, withdrawal")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixed-only",action="store_true",help="replay the original fixed-directory experiment")
    parser.add_argument("--joint",type=Path,action="append",help="repeat to compare actual output bytes")
    for arg in ["previous","broader","reference","guests"]:
        parser.add_argument("--"+arg,type=Path)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with TemporaryDirectory(prefix="elf-interp-live-") as directory:
        work = Path(directory)
        native(work)
        if any(vars(args).values()):
            assert args.joint and args.previous and args.broader and args.reference and args.guests, "guest exercise requires all five paths"
            for arch,order in [("mipsel","<"),("mips",">")]:
                guest(args, work, arch, order)
