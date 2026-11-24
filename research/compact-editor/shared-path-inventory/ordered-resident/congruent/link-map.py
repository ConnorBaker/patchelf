"""Read the active glibc ELF64 link map and the four originally exported objects."""
import ctypes as c
import json
from pathlib import Path
import sys


class Dynamic(c.Structure):
    _fields_ = [('tag', c.c_int64), ('value', c.c_uint64)]


class LinkMap(c.Structure):
    _fields_ = [('base', c.c_size_t), ('name', c.c_char_p), ('dynamic', c.POINTER(Dynamic))]


def address(value, size, base):
    """glibc may already have added the load base to the dynamic pointer."""
    for candidate in (value, base + value):
        for line in Path('/proc/self/maps').read_text().splitlines():
            span, permissions, *_ = line.split()
            start, end = (int(n, 16) for n in span.split('-'))
            if permissions.startswith('r') and start <= candidate and candidate + size <= end:
                return candidate
    raise ValueError('dynamic pointer outside readable mappings')


def observe(path):
    lib = c.CDLL(str(path.resolve()))
    system = c.CDLL(None)
    system.dlinfo.argtypes = [c.c_void_p, c.c_int, c.POINTER(c.POINTER(LinkMap))]
    handle = c.POINTER(LinkMap)()
    assert system.dlinfo(lib._handle, 2, c.byref(handle)) == 0  # RTLD_DI_LINKMAP
    mapping = handle.contents
    needed, strtab, strsz, soname, runpath, verneed = 1, 5, 10, 14, 29, 0x6ffffffe
    rows = {}
    for i in range(128):
        entry = mapping.dynamic[i]
        if entry.tag == 0:
            break
        if entry.tag in (needed, strtab, strsz, soname, runpath, verneed):
            if entry.tag in rows:
                raise ValueError('fixture requires a single occurrence of each selected tag')
            rows[entry.tag] = entry.value
    else:
        raise ValueError('unterminated DYNAMIC in fixture')

    pool = c.string_at(address(rows[strtab], rows[strsz], mapping.base), rows[strsz])
    version = address(rows[verneed], 8, mapping.base)
    indices = [rows[needed], rows[soname], c.c_uint32.from_address(version + 4).value, rows[runpath]]
    names = ('seen_needed', 'seen_soname', 'seen_version', 'seen_path')
    objects = [c.c_uint16.in_dll(lib, name) for name in names]
    return dict(file=str(path), result=lib.call(), size=path.stat().st_size, pool=len(pool),
                dynamic=c.addressof(mapping.dynamic.contents) - mapping.base, index=indices,
                words=[obj.value for obj in objects], offsets=[c.addressof(obj) - mapping.base for obj in objects],
                names=[pool[i:pool.index(0, i)].decode() for i in indices])


if __name__ == '__main__':
    print(json.dumps(observe(Path(sys.argv[1]))))
