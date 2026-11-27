"""Read an original mapped byte while the first RUNPATH reuses the former MIPS program directory."""
import argparse
from pathlib import Path
import re
import shutil
import struct
from tempfile import TemporaryDirectory

from replay import run

FIXTURES = Path(__file__).resolve().parents[3] / "tests/no-rpath-prebuild"
PATH = "/foo:/bar:/xxxxxxxxxxxxxxx"
SUITE = "/lib/ld-linux-aarch64.so.1"


def dynamic_pool(file):
    rows = run("readelf", "-SW", file)[0]
    found = re.search(rb"\s\.dynstr\s+STRTAB\s+([\da-f]+)\s+([\da-f]+)\s+([\da-f]+)", rows)
    va, pos, size = [int(v, 16) for v in found.groups()]
    assert int(re.search(rb"\(STRTAB\)\s+0x([\da-f]+)", run("readelf", "-dW", file)[0])[1], 16) == va
    return va, pos, file.read_bytes()[pos:pos+size]


def reader(original, dest, order, byte, span, typed):
    data = bytearray(original.read_bytes())
    word, half = struct.Struct(order+"I"), struct.Struct(order+"H")
    read = lambda p: word.unpack_from(data, p)[0]
    get = lambda p: half.unpack_from(data, p)[0]
    table, = [p for p in range(read(32), read(32)+get(48)*get(46), get(46)) if read(p+4) == 2]
    sym = read(table+16) + 74*read(table+36)
    assert get(sym+14) == 0xfff1 and byte < 0x8000
    # Upstream main now returns the byte at its original VA; o32's normal crt and libc still run.
    for i, op in enumerate([0x3c080040, 0x91020000+byte, 0, 0x03e00008, 0]):
        word.pack_into(data, 0x510+4*i, op)
    word.pack_into(data, sym+4, 0x400000+span[0])
    word.pack_into(data, sym+8, span[1])
    data[sym+12] = 0x11 if typed else 0x10
    dest.write_bytes(data)
    dest.chmod(0o755)


def check(args, work, arch, order, libs):
    original = FIXTURES / ("no-rpath-"+arch)
    guest = work / arch
    lib = guest / "lib"
    lib.mkdir(parents=True)
    (guest/"foo").mkdir()
    provider = guest / "foo/libc.so.6"
    shutil.copy2(libs/"ld.so.1", lib/"ld.so.1")
    shutil.copy2(libs/"libc.so.6", provider)
    conventional = f"/usr/{arch}-linux-gnu/lib/ld.so.1"
    genuine = guest/conventional.lstrip("/")
    genuine.parent.mkdir(parents=True)
    shutil.copy2(libs/"ld.so.1", genuine)
    (lib/Path(SUITE).name).symlink_to("ld.so.1")
    qemu = [args.qemu_dir/("qemu-"+arch), "-L", guest]

    def live(file, code=0, explicit=False, hello=False):
        env = ["-E","LD_LIBRARY_PATH=/foo"] if explicit else []
        for mode in [[], ["-E","LD_BIND_NOW=1"]]:
            stdout, _ = run(*qemu, *env, *mode, file, rc=code)
            if hello:
                assert stdout == b"Hello world\n"

    def intermediate(src, interp):
        m = work/"intermediate"
        run(args.broader, "--page-size", "4096", "--set-interpreter", interp, "--output", m, src)
        assert run(args.upstream, "--print-interpreter", m)[0] == (interp+"\n").encode()
        return m

    def setpath(tool, src, out, path=PATH, rc=0):
        if rc:
            out.write_bytes(b"previous")
        run(tool, "--set-rpath", path, "--output", out, src, rc=rc)
        if rc:
            assert out.read_bytes() == b"previous"
        return out

    mid, out = work/"intermediate", work/"selected"
    for interp in [SUITE, conventional]:
        intermediate(original, interp)
        live(mid, explicit=True, hello=True)
        live(mid, 127)
        setpath(args.previous, mid, work/"denied", rc=1)
        setpath(args.tool, mid, out)
        live(out, hello=True)
        assert b"libc.so.6 => /foo/libc.so.6 " in run(*qemu,lib/"ld.so.1","--list",out)[0]
        assert run(args.tool, "--print-rpath", "--set-rpath", PATH, "--output", work/"printed", mid)[0] == b"\n"
        assert (work/"printed").read_bytes() == out.read_bytes()
        _, _, old = dynamic_pool(mid)
        va, first, issued = dynamic_pool(out)
        assert issued == old+PATH.encode()+b"\0" and va == 0x400000+first
        old_file, new_file = mid.read_bytes(), out.read_bytes()
        table = struct.unpack_from(order+"I", old_file, 28)[0]
        stride, count = struct.unpack_from(order+"HH", old_file, 42)
        assert len(new_file) == len(old_file) and table == struct.unpack_from(order+"I", new_file, 28)[0]
        assert new_file[table:table+count*stride] == old_file[table:table+count*stride]
        provider.rename(guest/"foo/saved")
        live(out, 127)
        (guest/"foo/saved").rename(provider)
    running = setpath(args.upstream, out, work/"upstream-set", "/foo")
    live(running, hello=True)
    setpath(args.tool, out, work/"next-set", "/foo", rc=1)
    next_file = work/"upstream-rename"
    run(args.upstream, "--replace-needed","libc.so.6","libc.so.7","--output",next_file,out)
    run(args.tool, "--replace-needed","libc.so.6","libc.so.7","--output",work/"next-rename",out,rc=1)
    assert run(args.tool, "--print-needed",next_file)[0] == b"libc.so.7\n"
    (guest/"foo/libc.so.7").symlink_to("libc.so.6")
    first_rename = work/"upstream-direct"
    run(args.upstream, "--replace-needed","libc.so.6","libc.so.7","--output",first_rename,mid)
    live(first_rename, 0 if arch == "mipsel" else 255, explicit=True, hello=arch == "mipsel")
    if arch == "mipsel":
        live(next_file, hello=True)
        assert b"libc.so.7 => /foo/libc.so.7 " in run(*qemu,lib/"ld.so.1","--list",next_file)[0]
    else:
        live(next_file, 255)
    print(arch, "ordinary second SET and rename refused; C++ replacement guest", 0 if arch == "mipsel" else 255)
    (guest/"foo/libc.so.7").unlink()
    live(next_file, 127 if arch == "mipsel" else 255)

    mid = intermediate(original, SUITE)
    before = mid.read_bytes()
    setpath(args.tool, mid, out)
    va, first, issued = dynamic_pool(out)
    # Establish coordinates from the actual elected representation on this input.
    distinguish = next(n for n in range(len(issued)) if issued[n] != before[first+n])
    agree = next(n for n in range(len(issued)) if issued[n] == before[first+n])
    for idx, typed, whole in [(distinguish,False,False),(distinguish,True,False),(agree,True,False),(distinguish,False,True),(distinguish,True,True)]:
        off = first+idx
        span = (52,288) if whole else (off,1)
        watched = work/"original-watch"
        reader(original, watched, order, off, span, typed)
        intermediate(watched, SUITE)
        live(mid, before[off], explicit=True)
        if whole and typed:
            setpath(args.tool, mid, out, rc=1)
            continue
        setpath(args.tool, mid, out)
        _, selected, data = dynamic_pool(out)
        assert data == issued
        alternate = typed and idx == distinguish
        assert (selected != first) == alternate
        live(out, before[off] if typed else issued[idx])
        print(arch, "original byte", off, before[off], "->", out.read_bytes()[off], "registered length", span[1] if typed else 0, "pool", selected)
    mid = intermediate(original, SUITE)
    for name in ["libc.so.6","libalternate.so"]:
        for tool in [args.previous,args.tool]:
            run(tool,"--add-needed",name,"--output",work/"unavailable",mid,rc=1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ["tool","previous","broader","upstream","qemu-dir","mips-libs","mipsel-libs"]:
        parser.add_argument("--"+option, type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-resident-mips-") as scratch:
        work = Path(scratch)
        for arch, order in [("mips", ">"), ("mipsel", "<")]:
            check(args, work, arch, order, getattr(args,arch+"_libs"))
        for name, rc in [("libc.so.6",0),("libalternate.so",1)]:
            for tool, key in [(args.previous,"prior-add"),(args.tool,"selected-add")]:
                run(tool,"--add-needed",name,"--output",work/key,FIXTURES/"no-rpath-amd64",rc=rc)
            if not rc:
                assert (work/"prior-add").read_bytes() == (work/"selected-add").read_bytes()
