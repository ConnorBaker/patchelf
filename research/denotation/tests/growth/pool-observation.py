"""Can the expanded pool reading determine the ordinary reading at the selected growing REPLACE?"""
import ctypes as c
import argparse
import os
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
          c.string_at(m.base + watched, 1).hex(), c.string_at(m.base + original_va, width).hex())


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
            assert result == list(map(str, expected)), (path, result)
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


if __name__ == "__main__":
    if sys.argv[1:2] == ["--live"]:
        live(sys.argv[2], *map(int, sys.argv[3:]))
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("--broader", type=Path)
        parser.add_argument("--upstream", type=Path)
        with TemporaryDirectory(prefix="elf-observation-") as tmp:
            check(Path(tmp), parser.parse_args())
