"""Reopen the disjoint public outputs and the alternative using the released .strtab."""
import argparse
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
prior = runpy.run_path(str(here / "reverse-suffix.py"))
sections = prior["roles"]["inputs"]["sections"]
interp, path = prior["interp"], prior["path"]


def originals(work):
    low, high = (prior["original"](work, i, True) for i in [0, 1])
    raw, _, _, _, _, _, rows = sections["table"](low)
    symbols, strings = (rows[s][1] for s in (".symtab", ".strtab"))
    cell = symbols[4] + 49*symbols[9]
    name, _, _, kind, _, _ = struct.unpack_from("<IIIBBH", raw, cell)
    assert kind == 4 and raw[strings[4]+name:].split(b"\0",1)[0] == b"crtstuff.c"
    assert struct.unpack_from("<I", raw, 652) == (0,)
    data = bytearray(raw)
    struct.pack_into("<IIBBH", data, cell+4, 0x40028c, 1, 1, 0, 0xfff1)
    two = work / "declared-both"
    two.write_bytes(data)
    return [low, high, two]


def released(source, basis, out):
    old, _, _, _, _, _, old_rows = sections["table"](source)
    prior_tail = old_rows[".strtab"][1]
    raw, _, _, shoff, stride, _, rows = sections["table"](basis)
    i, section = rows[".interp"]
    t, tail = rows[".strtab"]
    start, end = section[4], tail[4]
    assert end == start + section[5] and raw[end:] == old[prior_tail[4]:]
    assert len(raw[end:]) == prior_tail[5] == tail[5]
    dest = prior_tail[4]
    va = 0x400000 + dest
    data = bytearray(raw[:start] + raw[end:])
    data[dest:dest+section[5]] = raw[start:end]
    struct.pack_into("<II", data, shoff+i*stride+12, va, dest)
    struct.pack_into("<I", data, shoff+t*stride+16, start)
    _, value = sections["static_symbol"](raw, 4, "<", rows, ".interp")
    struct.pack_into("<I", data, value, va)
    phoff, = struct.unpack_from("<I", data, 28)
    step, count = struct.unpack_from("<HH", data, 42)
    for pos in range(phoff, phoff+step*count, step):
        kind, off, _, _, nf, nm, _, _ = struct.unpack_from("<8I", data, pos)
        if kind == 3:
            struct.pack_into("<III", data, pos+4, dest, va, va)
        if kind == 1 and off+nf == end:
            struct.pack_into("<II", data, pos+16, nf-section[5], nm-section[5])
    out.write_bytes(data)


def replay(work, candidate, packed, upstream, kit):
    root = work / "root"
    private = root / "foo"
    private.mkdir(parents=True)
    loader = root / interp[1:]
    loader.parent.mkdir()
    loader.symlink_to(kit/"ld.so.1")
    (private/"libc.so.6").symlink_to(kit/"libc.so.6")

    def guest(file, code):
        file.chmod(0o755)
        for binding in [[], ["-E", "LD_BIND_NOW=1"]]:
            p = subprocess.run([kit/"qemu-mipsel", "-L", root, "-U", "LD_LIBRARY_PATH", "-U", "LD_BIND_NOW",
                                *binding, file], capture_output=True, timeout=30)
            assert p.returncode == code and (b"error while loading shared libraries" in p.stderr if code == 127
                                              else p.stderr == b""), (file, p)

    for j, (src, expected, width, index, length) in enumerate(zip(
            originals(work), [133,0,133], [389,138,389], [133,133,256], [9433,9182,9433])):
        out = work / "public"
        argv = ["--set-rpath", path, "--set-interpreter", interp, "--output"]
        subprocess.run([candidate,*argv,out,src],check=True)
        if packed:
            dst = work / ("packed-"+str(j))
            q = subprocess.run([packed,*argv,dst,src],capture_output=True)
            assert (q.returncode, dst.exists()) == ((1, False) if j==2 else (0,True))
            if j!=2:
                assert dst.stat().st_size == length
        smaller = work / "released"
        released(src, out, smaller)
        for f, size in [(out,length),(smaller,length-256)]:
            raw = f.read_bytes()
            assert len(raw)==size and not prior["conflicts"](f)
            assert raw[936:1069] == src.read_bytes()[936:1069]
            assert struct.unpack_from("<I",raw,500)==(width,) and struct.unpack_from("<I",raw,652)==(index,)
            query = ["--print-interpreter","--print-rpath","--print-needed"]
            assert subprocess.check_output([candidate,*query,f]).decode().splitlines() == [interp,path,"libc.so.6"]
            guest(f, expected)
            for dependency in ["libX.so.6","libc-priv.so.6"]:
                for flags in [[],["--no-clobber-old-sections"]]:
                    nxt = work / "renamed"
                    subprocess.run([upstream,*flags,"--replace-needed","libc.so.6",dependency,"--output",nxt,f],check=True)
                    assert not prior["conflicts"](nxt)
                    assert subprocess.check_output([upstream,*query,nxt]).decode().splitlines()==[interp,path,dependency]
                    provider = private / dependency
                    provider.symlink_to(kit/"libc.so.6")
                    guest(nxt, 8 if j==1 and dependency=="libX.so.6" else 0)
                    provider.unlink()
                    guest(nxt,127)
        print(src.name, length, width, index)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--originals", type=Path, help="only generate the three original inputs in this empty directory")
    for cli in ["candidate","packed","upstream","kit"]:
        p.add_argument("--"+cli,type=Path)
    args=p.parse_args()
    if args.originals:
        assert args.originals.is_dir() and not any(args.originals.iterdir())
        originals(args.originals)
    else:
        if not (args.candidate and args.upstream and args.kit):
            p.error("--candidate --upstream --kit are required for replay")
        with TemporaryDirectory() as tmp:
            replay(Path(tmp),args.candidate.resolve(),args.packed.resolve() if args.packed else None,
                   args.upstream.resolve(),args.kit.resolve())
