"""Replay the i386 compound with a file-byte subscriber to its local section symbol."""
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
model = runpy.run_path(str(HERE/"replay.py"))
Elf, INTERP, RUNPATH = (model[key] for key in ("Elf", "INTERP", "RUNPATH"))


def symbol(e):
    _, table = e.section(b".symtab")
    ordinal = next(i for i, s in enumerate(e.sections) if s == e.section(b".interp"))
    entries = range(table[4], table[4]+table[5], table[9])
    pos, = [i+4 for i in entries if struct.unpack_from("<BBH", e.data, i+12) == (3,0,ordinal)]
    return pos, struct.unpack_from("<I", e.data, pos)[0]


def alias(src, delta):
    e = Elf(src)
    data = bytearray(src)
    at, row = e.section(b".debug_ranges")
    assert row[2] == 0 and row[8] == 1
    struct.pack_into("<II", data, at+16, symbol(e)[0]+delta, 1)
    return bytes(data)


def released(src, edited):
    old, e = Elf(src), Elf(edited)
    pos, size = old.strings()[0]
    assert e.strings()[0][0] != pos and pos == 0x224 and 16+len(INTERP)+1 <= size
    spot, = [p for _,p in e.programs if p[0] == 1 and p[1] <= pos and pos+size <= p[1]+p[4]]
    new = pos+16
    addr = spot[2]+new-spot[1]
    sh, row = e.section(b".interp")
    ph, _ = e.program(3)
    data = bytearray(edited)
    data[row[4]:row[4]+row[5]] = bytes(row[5])
    data[new:new+row[5]] = INTERP+b"\0"
    struct.pack_into("<II", data, sh+12, addr, new)
    struct.pack_into("<III", data, ph+4, new, addr, spot[3]+new-spot[1])
    struct.pack_into("<I", data, symbol(e)[0], addr)
    assert data.count(INTERP+b"\0") == 1 and b"/lib/ld-linux.so.2\0" not in data
    return bytes(data)


def observe_memory(src):
    e = Elf(src)
    entry, = struct.unpack_from("<I", src, 24)
    probe = bytes.fromhex("0fb61d") + struct.pack("<I", 0x8048234) + bytes.fromhex("b801000000cd80")
    pos = e.affine(entry, len(probe))
    return src[:pos]+probe+src[pos+len(probe):]


def exercise(root, d, source, args, upstream, editor, candidate=None):
    guest = d/"guest"
    (guest/"lib").mkdir(parents=True)
    (guest/"foo").mkdir()
    archive = root/"research/cleanup/20261121/i386-standalone-set/sources-and-evidence.tar.gz"
    qemu = d/"qemu-i386"
    with tarfile.open(archive) as files:
        for member,dest in [("kit/usr/bin/qemu-i386-static",qemu),
                ("kit/cross-i386/prefix/usr/i686-linux-gnu/lib/ld-linux.so.2",guest/"lib"/INTERP.rsplit(b"/",1)[1].decode()),
                ("kit/cross-i386/prefix/usr/i686-linux-gnu/lib/libc.so.6",guest/"foo/libc.so.6")]:
            with files.extractfile(member) as inp, dest.open("wb") as out:
                shutil.copyfileobj(inp,out)
            dest.chmod(0o755)
    (guest/"lib/ld-linux.so.2").symlink_to(INTERP.rsplit(b"/",1)[1].decode())
    if candidate:
        candidate_guests(candidate,source.read_bytes(),args,[qemu,"-L",guest],d)
    for delta in [None,0,2]:
        raw = source.read_bytes() if delta is None else alias(source.read_bytes(),delta)
        for watched in [False,True] if delta == 0 else [False]:
            src = d/"subscribed"
            src.write_bytes(observe_memory(raw) if watched else raw)
            src.chmod(0o755)
            if watched:
                assert subprocess.run([qemu,"-L",guest,"-E","LD_LIBRARY_PATH=/foo",src]).returncode == 108
            for label,tool in [("upstream",upstream),("broader",editor),("repair",None),("released",None)]:
                dest = d/"with-alias"
                if tool:
                    subprocess.run([tool,*args,"--output",dest,src],check=True)
                elif label == "repair":
                    output = bytearray(dest.read_bytes())
                    e = Elf(output)
                    struct.pack_into("<I", output, symbol(e)[0], e.section(b".interp")[1][3])
                    dest.write_bytes(output)
                else:
                    dest.write_bytes(released(src.read_bytes(),dest.read_bytes()))
                e = Elf(dest.read_bytes())
                p, value = symbol(e)
                original_pos = symbol(Elf(raw))[0]
                original_word = e.data[original_pos:original_pos+4]
                assert original_word == dict(upstream=b"ZZZZ",broader=bytes.fromhex("34810408"),
                                             repair=bytes.fromhex("20a10408"),released=bytes.fromhex("34820408"))[label]
                for name in (b".hash",b".gnu.hash"):
                    old = Elf(raw).section(name)[1]
                    new = e.section(name)[1]
                    assert e.data[new[4]:new[4]+new[5]] == raw[old[4]:old[4]+old[5]]
                actual = None
                if delta is not None:
                    _, named = e.section(b".debug_ranges")
                    assert named[4:6] == (p+delta,1)
                    actual = e.data[p+delta]
                    assert actual == (4 if delta else dict(upstream=0x74,broader=0x34,repair=0x20,released=0x34)[label])
                    assert f"0x00000000 {actual:02x}" in subprocess.check_output(
                        ["readelf","-x",".debug_ranges",dest],text=True)
                addr = e.section(b".interp")[1][3]
                assert (value == addr) == (label != "broader")
                assert e.interp() == INTERP and e.strings()[1] == [(29,RUNPATH.decode()),*Elf(raw).strings()[1]]
                run = subprocess.run([qemu,"-L",guest,dest],capture_output=True)
                assert run.returncode == (dict(upstream=90,broader=108,repair=108,released=47)[label] if watched else 0)
                if not watched:
                    assert run.stdout == b"Hello world\n"
                print(label,delta,"memory" if watched else "ordinary",hex(p),hex(value),hex(addr),
                      actual,original_word.hex(),run.returncode,model["digest"](e.data))


def candidate_guests(tool, source, args, qemu, work):
    variant = runpy.run_path(str(HERE/"alternatives/check.py"))["source_variant"]
    inputs = [(n,variant(source,n),status) for n,status in [("original",0),("overlap",81),("disjoint",76)]]
    inputs += [("low",alias(source,0),None),("high",alias(source,2),0)]
    for name,data,expected in inputs:
        src, out = work/"candidate-source", work/"candidate-output"
        src.write_bytes(data)
        src.chmod(0o755)
        original = subprocess.run([*qemu,"-E","LD_LIBRARY_PATH=/foo",src],capture_output=True)
        assert original.returncode == (expected or 0)
        for compound in [False,True]:
            out.write_bytes(b"sentinel")
            out.chmod(0o755)
            flags = args if compound else args[:args.index("--set-rpath")]
            issued = subprocess.run([tool,*flags,"--output",out,src],capture_output=True)
            if issued.returncode:
                assert expected is None and out.read_bytes() == b"sentinel", (name,issued.stderr)
                continue
            e = Elf(out.read_bytes())
            assert symbol(e)[1] == e.section(b".interp")[1][3] and e.interp() == INTERP
            if name in ("low", "high"):
                _, sh = e.section(b".debug_ranges")
                assert e.data[sh[4]:sh[4]+sh[5]] == (b"4" if name == "low" else b"\x04")
            if compound:
                assert e.strings()[1] == [(29,RUNPATH.decode()),*Elf(data).strings()[1]]
            guest = subprocess.run([*qemu,*([] if compound else ["-E","LD_LIBRARY_PATH=/foo"]),out],capture_output=True)
            assert (guest.returncode,guest.stdout) == (original.returncode,original.stdout), (name,flags,guest)
        print("candidate",name,"origin guest",original.returncode)
