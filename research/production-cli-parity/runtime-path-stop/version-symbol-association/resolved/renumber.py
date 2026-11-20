"""Swap requirement slots 2 and 3 in this compiler-generated ELF64 fixture."""
import struct

def renumber(original):
    data = bytearray(original)
    phoff, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    ph = [struct.unpack_from("<II6Q", data, phoff+i*stride) for i in range(count)]
    def offset(va):
        start, = [p[2] + va-p[3] for p in ph if p[0] == 1 and p[3] <= va < p[3]+p[5]]
        return start
    dynamic, = [p for p in ph if p[0] == 2]
    tags = {}
    for at in range(dynamic[2], dynamic[2]+dynamic[5], 16):
        tag, value = struct.unpack_from("<QQ", data, at)
        if tag == 0:
            break
        tags[tag] = value
    def half(pos):
        return struct.unpack_from("<H", data, pos)[0]
    def swap(pos):
        n = half(pos)
        assert n in (2, 3), n
        struct.pack_into("<H", data, pos, 5-n)
    # This DSO imports anchor and api at ordinals 1 and 2.
    syms, pool = offset(tags[6]), offset(tags[5])
    versym = offset(tags[0x6ffffff0])
    for i, expected in [(1, b"anchor"), (2, b"api")]:
        idx, = struct.unpack_from("<I", data, syms+i*tags[11])
        assert data[pool+idx:data.index(0,pool+idx)] == expected
        swap(versym+2*i)
    needs = offset(tags[0x6ffffffe])
    count = half(needs+2)
    rel, next_group = struct.unpack_from("<II",data,needs+8)
    assert count == 2 and next_group == 0
    aux = needs+rel
    for i in range(count):
        swap(aux+6)  # vna_other
        step, = struct.unpack_from("<I",data,aux+12)
        assert bool(step) == (i+1 < count)
        aux += step
    assert sum(a != b for a,b in zip(original, data)) == 4
    return bytes(data)
