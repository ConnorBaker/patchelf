"""Independent bounded reader for the ordered tagged dynamic string references of a single ELF64 LE file."""
import struct

STRING_TAGS = frozenset([1,14,15,29,0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff])

def decode(data):
    if data[:6] != b"\x7fELF\x02\x01":
        raise ValueError("expected ELF64 little endian")
    phoff = struct.unpack_from("<Q", data, 32)[0]
    stride, count = struct.unpack_from("<HH", data, 54)
    phdrs = [struct.unpack_from("<IIQQQQQQ", data, phoff+i*stride) for i in range(count)]
    dynamic, = [p for p in phdrs if p[0] == 2]
    rows = []
    for pos in range(dynamic[2], dynamic[2]+dynamic[5], 16):
        tag, value = struct.unpack_from("<QQ", data, pos)
        if tag == 0:
            break
        rows.append((pos, tag, value))
    else:
        raise ValueError("missing terminator")
    ptr, = [v for _, tag,v in rows if tag == 5]
    size, = [v for _, tag,v in rows if tag == 10]
    load, = [p for p in phdrs if p[0]==1 and p[3] <= ptr and ptr+size <= p[3]+p[5]]
    offset = load[2] + ptr-load[3]
    if offset+size > len(data):
        raise ValueError("incomplete pool")
    pool = data[offset:offset+size]
    refs = []
    for _,tag,v in rows:
        if tag in STRING_TAGS:
            end = pool.index(0,v)
            refs.append([tag,pool[v:end].hex()])
    return rows, refs

def perturb(data, row_tag, new_tag=None, new_value=None):
    rows, _ = decode(data)
    pos, tag, val = next(r for r in rows if r[1]==row_tag)
    out = bytearray(data)
    struct.pack_into("<QQ",out,pos,new_tag if new_tag is not None else tag,
                     new_value if new_value is not None else val)
    return bytes(out)
