"""Independent bounded class/endian linked and runtime string observations."""
import struct

def roles(data):
    wide = data[4] == 2
    prefix = "<" if data[5] == 1 else ">"
    word = "Q" if wide else "I"
    get = lambda pattern, pos: struct.unpack_from(prefix + pattern, data, pos)
    ph, sh = get(word * 2, 32 if wide else 28)
    ps, pn, ss, sn = get("HHHH", 54 if wide else 42)
    sections = [get("IIQQQQIIQQ" if wide else "IIIIIIIIII", sh+i*ss) for i in range(sn)]
    programs = [get("IIQQQQQQ" if wide else "IIIIIIII", ph+i*ps) for i in range(pn)]
    tables = [(row[2],row[3],row[5],row[0]) if wide else (row[1],row[2],row[4],row[0]) for row in programs]
    def entries(pos, length):
        pairs = []
        for tag, value in struct.iter_unpack(prefix+word*2, data[pos:pos+length]):
            if tag == 0:
                return pairs
            pairs.append((tag, value))
        raise ValueError("unterminated dynamic table")
    def strings(rows, pos, length):
        out = []
        for tag, value in rows:
            if tag in (1, 14, 15, 29):
                assert value < length
                end = data.index(0, pos+value, pos+length)
                out.append([tag,data[pos+value:end].hex()])
        return out
    section, = [row for row in sections if row[1] == 6]
    linked = sections[section[6]]
    start, _, length, _ = next(row for row in tables if row[3] == 2)
    runtime = entries(start,length)
    address = dict(runtime)[5]
    size = dict(runtime)[10]
    mapped, = [offset+address-vaddr for offset,vaddr,n,kind in tables
               if kind == 1 and vaddr <= address and address+size <= vaddr+n]
    return {"section":strings(entries(section[4],section[5]),linked[4],linked[5]),
            "runtime":strings(runtime,mapped,size)}
