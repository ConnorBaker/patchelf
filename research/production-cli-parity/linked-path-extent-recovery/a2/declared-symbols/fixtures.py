"""Produce the independently linked AArch64 symbol-name and page-origin controls."""
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent

def build(out, *, stripped=False):
    subprocess.run(["as", "-o", "min.o", HERE / "min.s"], cwd=out, check=True)
    subprocess.run(["ld", *(["-s"] if stripped else []), "-shared", "--hash-style=sysv", "--enable-new-dtags",
                    "-soname", "libactual-observed-version.so.1", "-rpath",
                    "/independent/sufficiently/long/lookup/path", "-o", "base.so", "min.o"],
                   cwd=out, check=True)
    subprocess.run(["cc", "-O2", "-Wall", HERE / "app.c", "-ldl", "-o", "app"],
                   cwd=out, check=True)
    data = bytearray((out / "base.so").read_bytes())
    ph, sh = struct.unpack_from("<QQ", data, 32)
    programs = [(p, struct.unpack_from("<IIQQQQQQ", data, p))
                for p in range(ph, ph + 56 * struct.unpack_from("<H", data, 56)[0], 56)]
    sections = [(p, struct.unpack_from("<IIQQQQIIQQ", data, p))
                for p in range(sh, sh + 64 * struct.unpack_from("<H", data, 60)[0], 64)]
    _, dy = next(entry for entry in programs if entry[1][0] == 2)
    sym_at, sym = next(entry for entry in sections if entry[1][1] == 11)
    pool = sections[sym[6]][1][4]
    assert sym[5] == 48 and sym[9] == 24 and len(programs) == 5
    rows = [struct.unpack_from("<QQ", data, p) for p in range(dy[2], dy[2] + dy[5], 16)]
    path = next(r for r in rows if r[0] == 29)
    rows.remove(path)
    rows.insert(0, path)

    def redirected(address):
        result = data.copy()
        for i, (tag, value) in enumerate(rows):
            struct.pack_into("<QQ", result, dy[2] + 16 * i, tag, address if tag == 6 else value)
        struct.pack_into("<Q", result, sym_at + 16, address)
        return result

    sources = {name: redirected(dy[3] - 24 + delta)
               for name, delta in [("runtime-live", 0), ("runtime-equal", -4), ("disjoint", -24)]}
    for name, value in [("same-spelling", b"X\0"), ("same-empty", b"\0")]:
        copy = sources["runtime-live"].copy()
        for code in [14, 29]:
            copy[pool + code:pool + code + len(value)] = value
        sources[name] = copy
    for name, offset, address, alignment in [
            ("page", 0x11ef8, 0x30ef8, 4096), ("aligned", 0x1fef8, 0x3fef8, 65536)]:
        common = redirected(address)
        common.extend(bytes(offset + 4096 - len(common)))
        common[offset:offset + 48] = data[sym[4]:sym[4] + 48]
        struct.pack_into("<Q", common, sym_at + 24, offset)
        struct.pack_into("<IIQQQQQQ", common, programs[3][0], 1, 4, offset, address, address,
                         48, 48, alignment)
        for variant, later in [("same", offset + 136), ("shadow", 0xff80)]:
            copy = common.copy()
            struct.pack_into("<IIQQQQQQ", copy, programs[4][0], 1, 4, later, address + 136,
                             address + 136, 1, 1, alignment)
            sources[f"{name}-{variant}"] = copy
    for name, body in sources.items():
        (out / f"{name}.so").write_bytes(body)
    return sources.keys()

if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--stripped", action="store_true")
    args = parser.parse_args()
    build(args.out, stripped=args.stripped)
