"""Can the expanded pool reading determine the ordinary reading at the selected growing REPLACE?"""
import ctypes as c
import argparse
from hashlib import sha256
import os
import shutil
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
THEORY = HERE.parents[3] / "theory"
sys.path.insert(0, str(THEORY / "tests"))
from table_extent import COMMAND, READERS, alias_case, fixture


def live(file, watched, original_va, width):
    pair = c.c_ulong * 2
    class LinkMap(c.Structure):
        _fields_ = [("base", c.c_ulong), ("name", c.c_char_p), ("dynamic", c.POINTER(pair))]
    loader = c.CDLL(None)
    loader.dlopen.argtypes = [c.c_char_p, c.c_int]
    loader.dlopen.restype = c.c_void_p
    handle = loader.dlopen(os.fsencode(file), os.RTLD_NOW if os.getenv("LD_BIND_NOW") else os.RTLD_LAZY)
    assert handle
    library = c.CDLL(None, handle=handle)
    obj = c.POINTER(LinkMap)()
    assert loader.dlinfo(c.c_void_p(handle), 2, c.byref(obj)) == 0
    m = obj.contents
    tags = {}
    for tag, value in m.dynamic:
        if tag == 0:
            break
        tags[tag] = value
    begin = tags[5] - m.base
    print(library.call(), getattr(library, "old.so")(), begin, tags[10], int(begin <= watched < begin + tags[10]),
          c.string_at(m.base + watched, 1).hex(), c.string_at(m.base + original_va, width).hex(),
          tags[23] - m.base, c.string_at(tags[23], tags[2]).hex())


def plt_table(raw):
    ps, ss = READERS["rows"](raw)
    rows, _, _, _, _, pool = READERS["roots"](raw, ps, ss)
    tags = {tag: (value, word) for tag, value, word in rows}
    va, pointer = tags[23]
    width = tags[2][0]
    assert tags[20][0] == 7 and width == 24
    labels = ss[struct.unpack_from("<H", raw, 62)[0]][1]
    (index, row, table), = [(i, row, s) for i, (row, s) in enumerate(ss)
        if READERS["spelling"](raw[labels[4]:labels[4]+labels[5]], s[0]) == b".rela.plt"]
    assert (table[1], table[3], table[5], table[9]) == (4, va, width, width)
    (ph, load), = [(p, l) for p, l in ps if l[0] == 1 and l[3] <= va and va+width <= l[3]+l[5]]
    assert table[4] == load[2]+va-load[3]
    wire = raw[table[4]:table[4]+width]
    dest, info, addend = struct.unpack("<QQq", wire)
    sym = ss[table[6]][1]
    assert (sym[1], sym[3], sym[9]) == (11, tags[6][0], tags[11][0]) and (info & 0xffffffff, addend) == (1026, 0)
    name = struct.unpack_from("<I", raw, sym[4]+sym[9]*(info >> 32))[0]
    assert READERS["spelling"](pool, name) == b"answer" and any(
        p[0] == 1 and p[1] & 2 and p[3] <= dest < p[3]+p[6] for _, p in ps)
    return index, row, table, ph, load, pointer, wire


def move_plt(raw):
    index, row, table, ph, load, pointer, wire = plt_table(raw)
    ps, ss = READERS["rows"](raw)
    fields, _, sz, pool_row, start, pool = READERS["roots"](raw, ps, ss)
    needed, = [p for tag, _, p in fields if tag == 1]
    pos, va = load[2]+load[5], load[3]+load[6]
    pool_end, width = start+len(pool), len(wire)
    assert load[1] == 5 and load[5] == load[6] and raw[pos:pos+width] == bytes(width)
    assert pool_end <= table[4] < pool_end+4 <= table[4]+width
    assert all(s[1] == 8 or not s[5] or s[4] >= pos+width or s[4]+s[5] <= pos for _, s in ss)
    b = bytearray(raw)
    b[pos:pos+width] = wire
    b[pool_end:pool_end+4] = b"box\0"
    words = [(ph+32, load[5]+width), (ph+40, load[6]+width), (row+16, va), (row+24, pos),
             (pointer, va), (sz, len(pool)+4), (pool_row+32, len(pool)+4), (needed, len(pool))]
    cursors = [at for _, s in ss if s[1] in [2, 11] for at in range(s[4], s[4]+s[5], s[9])
               if raw[at+4] & 15 == 3 and struct.unpack_from("<H", raw, at+6)[0] == index]
    cursor, = cursors
    assert struct.unpack_from("<Q", raw, cursor+8)[0] == table[3]
    for at, value in [*words, (cursor+8, va)]:
        struct.pack_into("<Q", b, at, value)
    fresh = plt_table(b)
    assert fresh[2][3:6] == (va, pos, width) and fresh[2][6:] == table[6:] and fresh[-1] == wire and len(b) == len(raw)
    assert all(b[s[4]:s[4]+s[5]] == raw[s[4]:s[4]+s[5]] for _, s in ss if s[1] in [5, 11, 0x6ffffff6])
    return b, table[3], va, wire


def check(tmp, args):
    root, *_ = fixture(tmp, "A")
    (root / "box").write_bytes((root / "libnew.so").read_bytes())
    original = alias_case(root, "old.so")
    raw = original.read_bytes()
    ps, ss = READERS["rows"](raw)
    fields, _, size, _, _, pool = READERS["roots"](raw, ps, ss)
    pool_va, = [v for tag, v, _ in fields if tag == 5]
    need, = [pos for tag, _, pos in fields if tag == 1]
    dy, = [p for _, p in ps if p[0] == 2]
    high = dy[3] + need - dy[2] + 7
    sy, = [s for _, s in ss if s[1] == 2]
    # The compact source's anonymous local STT_FILE entry can supply a one-byte static object.
    slot = sy[4] + 17 * sy[9]
    assert struct.unpack_from("<IB", raw, slot) == (0, 4)
    def make(name, addr, shndx=0xfff1, swap=False):
        b = bytearray(raw)
        struct.pack_into("<BBHQQ", b, slot + 4, 1, 0, shndx, addr, 1)
        if swap:
            x, y = need - 8, size - 8
            b[x:x+16], b[y:y+16] = b[y:y+16], b[x:x+16]
        dest = root / name
        dest.write_bytes(b)
        return dest

    old = make("old-pool", pool_va + 1)
    neighbor = make("before-pool", pool_va - 1)
    pairs = [make(f"operand-{idx}-{int(swap)}", high, idx, swap)
             for idx in [0xfff1, 42] for swap in [False, True]]
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", HERE / "PoolObservation.lean",
                    old, neighbor, *pairs], cwd=THEORY, check=True)
    def replace(src, dst, ok, command=COMMAND):
        dst.write_bytes(b"unpublished")
        run = subprocess.run([command, "--replace-needed", "libold.so", "box", "--output", dst, src], capture_output=True)
        assert (run.returncode == 0) == ok and (ok or dst.read_bytes() == b"unpublished")
    def observe(path, watched, expected):
        for now in [False, True]:
            env = {k: v for k, v in os.environ.items() if k != "LD_BIND_NOW"}
            if now:
                env["LD_BIND_NOW"] = "1"
            result = subprocess.check_output([sys.executable, "-B", __file__, "--live", path,
                str(watched), str(pool_va), str(len(pool))], env=env, text=True).split()
            assert result[:len(expected)] == list(map(str, expected)), (path, result)
    dest = root / "published"
    replace(original, dest, True)
    result = dest.read_bytes()
    assert len(result) == len(raw)
    changes = [(i, b) for i, (a, b) in enumerate(zip(raw, result)) if a != b]
    for src in [old, neighbor, *pairs]:
        replace(src, dest, src not in [old, *pairs[2:]])
        if src in pairs[2:]:
            continue
        watched = pool_va + 1 if src == old else pool_va - 1 if src == neighbor else high
        if src == old:
            with_object = bytearray(old.read_bytes())
            for i, b in changes:
                assert with_object[i] == raw[i]
                with_object[i] = b
            dest.write_bytes(with_object)
        for f, expected in [(src, 31), (dest, 79)]:
            backing, = [p[2]+watched-p[3] for _, p in ps if p[0] == 1 and p[3] <= watched < p[3]+p[5]]
            pos, size = (pool_va, len(pool)) if f == src else (816, 35)
            observe(f, watched, [expected, 46, pos, size, int(f == src and src == old), f"{raw[backing]:02x}", pool.hex()])
    for exe, va, byte, prefix in [(args.broader, 816, "63", pool), (args.upstream, 197776, "5a", b"Z"*len(pool))]:
        if exe:
            replace(old, dest, True, exe)
            observe(dest, pool_va + 1, [79, 46, va, 35, 0, byte, prefix.hex()])
    # A second source-derived placement preserves the watched byte AND membership.
    source = old.read_bytes()
    both, old_rela, new_rela, wire = move_plt(source)
    dest.write_bytes(both)
    assert sum(a != b for a, b in zip(source, both, strict=True)) == 21
    if sha256(source).hexdigest() == "e8126a60b5a72ff6f84939e0f7d4480f975d2e4fb236500a71c3d44370bb8ddd":
        assert sha256(both).hexdigest() == "1a8e69559f26d3befd5c436abf4c539a3f8d1c3b0cb30e33b8a2dbb2b8aff594"
    assert subprocess.check_output([COMMAND, "--print-needed", dest]) == b"box\n"
    subprocess.run(["lake", "env", "lean", "--run", HERE / "EnrolledPool.lean", "--compare",
                    old, dest, "libold.so", "box"], cwd=THEORY, check=True)
    if args.anchored:
        # Re-elaborate every affected transitive dependency of the actual unmarked file entry.
        build = tmp / "origin-build"
        modules = build / "theory/ElfTheory"
        modules.mkdir(parents=True)
        names = ["PoolUses","Removal","Replacement","CacheEdit","TableReplacement","CachedReplacement"]
        for path in (THEORY/".lake/build/lib/lean/ElfTheory").glob("*.olean"):
            if path.stem not in names: (modules/path.name).symlink_to(path)
        for name in names:
            shutil.copyfile(THEORY/"ElfTheory"/(name+".lean"),modules/(name+".lean"))
        with (HERE/"pool-origin-readers.patch").open("rb") as patch:
            subprocess.run(["patch","--fuzz=0","-p1"],cwd=build,stdin=patch,check=True)
        env = os.environ | {"LEAN_PATH":os.pathsep.join(map(str,[modules.parent,
            THEORY/".lake/build/lib/lean",THEORY.parent/"editor/.lake/build/lib/lean"]))}
        for name in names:
            mod="ElfTheory/"+name
            subprocess.run(["lean","-DwarningAsError=true","-o",mod+".olean",mod+".lean"],
                           cwd=modules.parent,env=env,check=True)
        for addr in [None,old_rela,new_rela+2]:
            src = root / "declared-pair"
            bs = bytearray(source)
            if addr is not None:
                row = sy[4]+14*sy[9]
                assert bs[row+4]==4
                struct.pack_into("<BBHQQ",bs,row+4,1,0,0xfff1,addr,1)
            src.write_bytes(bs)
            replace(src,dest,False)
            run = subprocess.run(["lean","-DwarningAsError=true","--run",HERE/"ProjectedPoolCheck.lean",
                                  src,dest,str(pool_va+1),str(old_rela)],cwd=modules.parent,env=env)
            assert run.returncode==(1 if addr==new_rela+2 else 0)
            if run.returncode:
                assert dest.read_bytes()==b"unpublished"
            else:
                observe(dest,pool_va+1,[79,46,new_rela,len(pool)+4,0,"63",pool.hex(),old_rela,wire.hex()])
                observe(dest,old_rela,[79,46,new_rela,len(pool)+4,0,"00",pool.hex(),old_rela,wire.hex()])
        dest.write_bytes(both)
    for path, value, width, via in [(old, 31, len(pool), old_rela), (dest, 79, len(pool)+4, new_rela)]:
        for at, initial, final in [(pool_va+1, 99, 99), (old_rela, 0, 111), (new_rela+2, 0, 2)]:
            observe(path, at, [value, 46, pool_va, width, int(pool_va <= at < pool_va+width),
                                f"{initial if path == old else final:02x}", pool.hex(), via, wire.hex()])


if __name__ == "__main__":
    if sys.argv[1:2] == ["--live"]:
        live(sys.argv[2], *map(int, sys.argv[3:]))
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("--broader", type=Path)
        parser.add_argument("--upstream", type=Path)
        parser.add_argument("--anchored", action="store_true", help="compile and test original-target acquisition")
        with TemporaryDirectory(prefix="elf-observation-") as tmp:
            check(Path(tmp), parser.parse_args())
