"""One-window realization of the literal compound command on a SHA-bound GNU i386 family."""
import argparse
from hashlib import sha256
from pathlib import Path
import resource
import runpy
import shutil
import signal
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
comparators = runpy.run_path(str(HERE.parent / "alternatives/check.py"))
Elf = comparators["Elf"]
INTERP, PATH = (comparators[k].encode() for k in ("name", "path"))
NATIVE = "19d131f2c6fe680714cd17bff5c567dad9bad2585b31f5b1b39769657d2dc276"


def digest(data):
    return sha256(data).hexdigest()


def put(path, contents):
    path.write_bytes(contents)
    path.chmod(0o755)


def joint(src, path, avoid_occupied=True):
    """Single reservation on these ELF32LE ET_EXEC sources. Construct all assignments from the original."""
    e = Elf(src)
    (oldpos, extent), names = e.strings()
    assert e.interp() == b"/lib/ld-linux.so.2" and names == [(1, "libc.so.6")]
    pool = src[oldpos:oldpos + extent]
    stored = pool.find(path + b"\0")
    index = len(pool) if stored < 0 else stored
    raw = INTERP + b"\0"
    grown = pool + path + b"\0" if stored < 0 else b""
    payload = raw + grown

    sh_interp, original = e.section(b".interp")
    sh_pool, _ = e.section(b".dynstr")
    _, dyn = e.section(b".dynamic")
    phdr_index, interp_index = (next(i for i, (_, r) in enumerate(e.programs) if r[0] == t) for t in (6, 3))
    table = [list(row) for _, row in e.programs]
    loads = [r for r in table if r[0] == 1]
    base = loads[0][2]
    table_size = (len(table) + 1) * 32
    size = table_size + len(payload)
    start = (len(src) + 4095) // 4096 * 4096
    if avoid_occupied:
        def overlaps(r):
            return base + start < (r[2]+r[5]+4095)//4096*4096 and r[2]//4096*4096 < base+start+size
        while any(overlaps(r) for r in loads):
            start += 4096
    pos = start + table_size
    va, pool_pos = base + pos, pos + len(raw)
    table[phdr_index][1:6] = [start, base+start, base+start, table_size, table_size]
    table[interp_index][1:6] = [pos, va, va, len(raw), len(raw)]
    cut = next((k for k, r in enumerate(table) if avoid_occupied and r[0] == 1 and base+start < r[2]), len(table))
    table.insert(cut, [1, start, base+start, base+start, size, size, 4, 4096])
    out = bytearray(src) + bytes(start-len(src)) + b"".join(struct.pack("<8I", *r) for r in table) + payload
    struct.pack_into("<I", out, 28, start)
    struct.pack_into("<H", out, 44, len(table))
    struct.pack_into("<3I", out, sh_interp+12, va, pos, len(raw))
    out[original[4]:original[4]+original[5]] = bytes(original[5])
    if grown:
        struct.pack_into("<3I", out, sh_pool+12, base+pool_pos, pool_pos, len(grown))
    rows = [(29, index)]
    for t, v in struct.iter_unpack("<2I", src[dyn[4]:dyn[4]+dyn[5]]):
        if not t:
            break
        if grown and t in (5, 10):
            v = base+pool_pos if t == 5 else len(grown)
        rows.append((t, v))
    records = b"".join(struct.pack("<2I", *r) for r in rows)
    assert len(records)+8 <= dyn[5] and src[dyn[4]+len(records):dyn[4]+len(records)+8] == bytes(8)
    out[dyn[4]:dyn[4]+len(records)] = records
    return bytes(out)


def watch(src, page):
    b = bytearray(src)
    e = Elf(src)
    entry = e.affine(struct.unpack_from("<I", src, 24)[0], 17)
    if page:
        # A genuine later LOAD covers the next page, with a defined one-byte local object at its base.
        address = 0x804b000
        row, _ = e.program(0x6474e551)
        struct.pack_into("<8I", b, row, 1, 4096, address, address, 1, 1, 4, 4096)
        _, syms = e.section(b".symtab")
        sym = syms[4]+41*16
        assert b[sym+12] & 15 == 1
        struct.pack_into("<II", b, sym+4, address, 1)
        struct.pack_into("<H", b, sym+14, 0xfff1)
        probe = bytes.fromhex("0fb61d") + struct.pack("<I", address) + bytes.fromhex("b801000000cd80")
    else:
        # Read e_phnum from the original header and exit with its low bit; no STT_OBJECT advertises this read.
        probe = bytes.fromhex("0fb61d2c80040883e301b801000000cd80")
    b[entry:entry+len(probe)] = probe
    return bytes(b)


def replay(editor, qemu, loader, libc, d):
    assert digest(editor.read_bytes()) == NATIVE
    source = (HERE.parents[4]/"tests/no-rpath-prebuild/no-rpath-i386").read_bytes()
    assert digest(source) == comparators["parent"]["SOURCE"]
    guest = d/"guest"
    (guest/"lib").mkdir(parents=True)
    (guest/"foo").mkdir()
    shutil.copyfile(loader, guest/"lib/ld-linux.so.2")
    (guest/"lib/ld-linux-aarch64.so.1").symlink_to("ld-linux.so.2")
    shutil.copyfile(libc, guest/"foo/libc.so.6")
    orig, ordinary, direct = (d/n for n in ("source", "ordinary", "direct"))
    def cmd(*args, **kw):
        return subprocess.run(args, capture_output=True, timeout=20, **kw)
    def execute(file, env=False):
        res = cmd(qemu, "-L", guest, *(["-E", "LD_LIBRARY_PATH=/foo"] if env else []), file)
        assert not res.stderr, res
        return (res.returncode, res.stdout)
    prints = ["--print-interpreter", "--print-rpath", "--print-needed"]
    def edit(path, extra=(), **kw):
        return cmd(editor, *prints, *extra, "--page-size", "4096", "--set-interpreter", INTERP,
                   "--set-rpath", path, "--output", ordinary, orig, **kw)
    held, parity = watch(source, True), watch(source, False)
    long = b"/foo:" + b"x"*3702
    over = b"/foo:" + b"x"*3740
    for name, src, path, saved, changed, equal in [
        ("official",source,PATH,0,0,True),
        ("whole",comparators["source_variant"](source,"whole"),PATH,0,0,True),
        ("live",comparators["source_variant"](source,"overlap"),PATH,81,81,True),
        ("stored",source,b"libc.so.6",0,0,True), ("suffix",source,b"bc.so.6",0,0,True),
        ("new-equal-width",source,b"x"*9,0,0,True), ("cross",source,long,0,0,False),
        ("one-char-past",source,long+b"Y",0,0,False), ("late-provider",source,b"/"+3702*b"x"+b":/foo",0,0,False),
        ("parity",parity,long,0,1,False), ("occupied",held,over,0,0,False)]:
        put(orig, src)
        put(direct, joint(src, path))
        assert execute(orig, True)[0] == saved
        res = edit(path)
        assert (res.returncode, res.stdout, res.stderr) == (0,b"/lib/ld-linux.so.2\n\nlibc.so.6\n",b""),res
        assert (ordinary.read_bytes() == direct.read_bytes()) == equal
        for file, status in ((ordinary, saved), (direct, changed)):
            e = Elf(file.read_bytes())
            assert e.interp() == INTERP and e.strings()[1] == [(29, path.decode()), (1, "libc.so.6")]
            assert cmd(editor,*prints,file).stdout == INTERP+b"\n"+path+b"\nlibc.so.6\n"
            result = execute(file, b"/foo" not in path.split(b":"))
            assert result == (status, b"Hello world\n" if name not in ("live","parity","occupied") else b""), result
        print(name, len(ordinary.read_bytes()), len(direct.read_bytes()), digest(direct.read_bytes()), saved, changed)
        if name == "late-provider":
            # No LD_LIBRARY_PATH. The only provider directory ends on the next file page.
            late = bytearray(direct.read_bytes())
            (beg, size), _ = Elf(late).strings()
            last = beg+size-2
            assert last == 12288 and late[last-3:last+2] == b"/foo\0"
            late[last] = ord("p")
            put(direct, late)
            bad = cmd(qemu, "-L", guest, direct)
            assert bad.returncode == 127 and b"libc.so.6" in bad.stderr
            print("provider-final-byte", last, bad.returncode)
        if name == "occupied":
            put(direct, joint(src, path, False))
            assert Elf(direct.read_bytes()).strings()[1][0][1].encode() == path
            assert execute(direct) == (120,b"")
            print("occupied-without-guard", digest(direct.read_bytes()), 120)
    put(orig, source+b"NixOS\0")
    put(ordinary, b"prior")
    err = edit(PATH, ["--print-execstack"])
    assert err.returncode == 1 and err.stdout == b"/lib/ld-linux.so.2\n\nexecstack: -\n"
    assert err.stderr == b"patchelf: cache-bearing ELF requires invalidation\n" and ordinary.read_bytes() == b"prior"
    put(orig, source)
    before = orig.stat().st_mtime_ns
    noop = [editor, "--set-interpreter", Elf(source).interp(), "--set-rpath", ""]
    assert cmd(*noop, orig).returncode == 0 and orig.stat().st_mtime_ns == before
    assert cmd(*noop, "--output", ordinary, orig).returncode == 0 and ordinary.read_bytes() == source
    def limit():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (64,64))
    failed = edit(PATH, preexec_fn=limit)
    assert failed.returncode == 1 and ordinary.read_bytes() == joint(source, PATH)[:64]
    print("cache refusal left prior output; no-op preserved mtime; explicit no-op copied; capped publication left 64 bytes")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("editor", "qemu", "loader", "libc"):
        ap.add_argument(arg, type=Path)
    a = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="one-window-i386-") as td:
        replay(a.editor.resolve(), a.qemu.resolve(), a.loader.resolve(), a.libc.resolve(), Path(td))
