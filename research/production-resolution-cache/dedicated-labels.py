"""Vary only the spelling a retired section's zero name index resolves to."""
from pathlib import Path
import struct
import subprocess

CACHE = b".note.nixos.ldcache"
CHECK = Path(__file__).with_name("DedicatedPackageCheck.lean").resolve()


def exercise(directory, original, env):
    data = original.read_bytes()
    assert data[:6] == b"\x7fELF\x02\x01"
    table, = struct.unpack_from("<Q", data, 40)
    stride, count, labels = struct.unpack_from("<HHH", data, 58)
    string_row = table + labels * stride
    offset, size = struct.unpack_from("<QQ", data, string_row + 24)
    pool = data[offset:offset + size]
    assert len(pool) == size and pool[:1] == bytes(1)

    def spelling(strings, index):
        return strings[index:strings.index(0, index)]

    names = [spelling(pool, struct.unpack_from("<I", data, table+i*stride)[0]) for i in range(1, count)]
    cache_index = names.index(CACHE) + 1
    assert names.count(CACHE) == 1
    provider = subprocess.check_output([directory/"call", original])
    for label, result in [(b".unrelated", "certified"), (CACHE, "refused")]:
        # Deliberately noncanonical string table. All elected source section names stay the same.
        prefix = label + bytes(1)
        new_pool = prefix + pool
        edited = bytearray(data)
        struct.pack_into("<QQ", edited, string_row + 24, len(data), len(new_pool))
        for i in range(1, count):
            pos = table+i*stride
            index, = struct.unpack_from("<I", data, pos)
            struct.pack_into("<I", edited, pos, index + len(prefix))
            assert spelling(new_pool, index + len(prefix)) == names[i-1]
        edited.extend(new_pool)
        src = directory / ("name-zero-" + result + ".so")
        out = src.with_suffix(".out")
        src.write_bytes(edited)
        assert subprocess.check_output([directory/"call", src]) == provider
        subprocess.run(["lean", "--run", CHECK, src, out, result], env=env, check=True)
        if result == "certified":
            published = out.read_bytes()
            assert published[table+cache_index*stride:table+(cache_index+1)*stride] == bytes(stride)
            assert subprocess.check_output([directory/"call", out]) == provider
        else:
            assert not out.exists()
        assert spelling(new_pool, 0) == label
