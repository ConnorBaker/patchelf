"""Compare the declared ELF64 symbol rows on one cached source and its published file."""
import json
import struct
import sys
from pathlib import Path


def sections(path):
    data = Path(path).read_bytes()
    assert data[:6] == b"\x7fELF\x02\x01"
    start, = struct.unpack_from("<Q", data, 40)
    size, count, names = struct.unpack_from("<HHH", data, 58)
    wire = struct.Struct("<II4QII2Q")
    assert size == wire.size and start + size * count <= len(data)
    rows = [wire.unpack_from(data, start + size * i) for i in range(count)]
    return data, rows, rows[names]


def string(data, pool, offset):
    assert offset < pool[5] and pool[4] + pool[5] <= len(data)
    at = pool[4] + offset
    return data[at:data.index(0, at, pool[4] + pool[5])]


def symbols(data, rows, table):
    entry = struct.Struct("<IBBHQQ")
    assert table[9] == entry.size and table[5] % entry.size == 0
    assert table[4] + table[5] <= len(data)
    pool = rows[table[6]]
    assert pool[1] == 3
    for at in range(table[4], table[4] + table[5], entry.size):
        symbol = entry.unpack_from(data, at)
        yield symbol, string(data, pool, symbol[0])


def compare(before, after):
    src, old, names = sections(before)
    out, new, _ = sections(after)
    cache, = [i for i, sh in enumerate(old)
              if sh[1] == 7 and string(src, names, sh[0]) == b".note.nixos.ldcache"]
    assert len(new) + 1 == len(old)
    tables = []
    for i, sh in enumerate(old):
        if sh[1] not in (2, 11):
            continue
        j = i - int(i > cache)
        target = new[j]
        assert sh[1] == target[1]
        changed = []
        count = 0
        for idx, ((a, name), (b, current_name)) in enumerate(zip(
                symbols(src, old, sh), symbols(out, new, target), strict=True)):
            index = a[3]
            assert index != 0xffff  # these fixtures require no extended-index lookup
            expected = 0 if index == cache else index - int(cache < index < len(old))
            assert a[:3] == b[:3] and a[4:] == b[4:] and b[3] == expected
            assert name == current_name
            count += 1
            if a != b:
                changed.append([idx, index, b[3]])
        tables.append(dict(source=i, emitted=j, kind=sh[1], symbols=count, changed=changed))
    assert tables
    return dict(cache=cache, originalSections=len(old), tables=tables)


if __name__ == "__main__":
    print(json.dumps(compare(*sys.argv[1:]), indent=2))
