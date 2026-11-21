"""Give the linked .dynstr a separate backed pool with a different duplicate index."""
from pathlib import Path
from struct import pack_into, unpack_from

def split(name):
    data = bytearray(Path(name).read_bytes())
    sht = unpack_from('<I', data, 32)[0]
    row_size = unpack_from('<H', data, 46)[0]
    pool = sht + 8 * row_size
    _, source, size = unpack_from('<III', data, pool + 12)
    target = (len(data) + 4095) & ~4095
    data.extend(bytes(target + size - len(data)))
    pht = unpack_from('<I', data, 28)[0]
    spare = pht + 9 * 32
    assert unpack_from('<I', data, spare)[0] == 4
    addr = 0xA000000
    pack_into('<8I', data, spare, 1, target, addr, addr, size, size, 4, 4096)
    data[target:target + size] = data[source:source + size]
    assert data[target + 34:target + 44] == b'libfoo.so\0'
    data[target + 34:target + 44] = b'libc.so.6\0'
    pack_into('<II', data, pool + 12, addr, target)
    Path(name + '.split').write_bytes(data)
    return data, target

split('witnessed-plain')
empty, start = split('witnessed')
assert empty[start + 116:start + 126] == b'libfoo.so\0'
assert empty[start + 74:start + 84] == b'libc.so.6\0'
empty[start + 116:start + 126] = b'libc.so.6\0'
empty[start + 74:start + 84] = b'libfoo.so\0'
Path('witnessed.no-common').write_bytes(empty)
