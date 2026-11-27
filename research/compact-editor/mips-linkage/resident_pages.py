"""Page ownership checks for the two upstream O32 files. The caller runs their actual guests."""
import struct

WORLDS = [4096, 8192, 16384, 32768, 65536]


def pages(raw, order, q):
    """Elect the last LOAD on each virtual page and its file-backed part, through the EOF zero tail."""
    read = lambda p: struct.unpack_from(order+"I", raw, p)[0]
    start = read(28)
    stride,count = struct.unpack_from(order+"HH", raw, 42)
    result = {}
    for p in range(start, start+stride*count, stride):
        kind, off, va, _, size, extent, flags, _ = struct.unpack_from(order+"8I", raw, p)
        if kind != 1 or extent == 0:
            continue
        assert size <= extent and off % q == va % q
        first = va//q*q
        for at in range(first, va+extent, q):
            origin = off//q*q+at-first
            backed = q if size == extent else max(0, min(q, va+size-at))
            if size == 0:
                backed = 0
            # A partial final file page supplies zeros to its boundary.
            backed = min(backed,max(0,((len(raw)+q-1)//q)*q-origin))
            result[at] = (flags,origin,backed)
    return result


def aliases(mapping, pos):
    return sorted(va+pos-lo for va,(flags,lo,n) in mapping.items() if flags&4 and lo <= pos < lo+n)


def fresh_page(src, work, order, payload):
    """Consume a dormant program-header row, keeping the original ordered LOADs ahead of the new one."""
    raw = src.read_bytes()
    word, half = struct.Struct(order+"I"), struct.Struct(order+"H")
    read = lambda p: word.unpack_from(raw, p)[0]
    get = lambda p: half.unpack_from(raw, p)[0]
    table, stride, ph = read(32), get(46), read(28)
    pool, symbols, strings = [table+i*stride for i in [8,41,42]]
    pos, va = 65536, 0x430000
    spare, last = ph+8*get(42), ph+9*get(42)
    assert read(spare)==0 and read(last)==1 and last-spare==32
    assert raw[pos:pos+65536] == bytes(65536)
    for q in WORLDS:
        elected = pages(raw,order,q)
        # Include possible *other* virtual origins, and both source bytes and original EOF zeros.
        assert all(aliases(elected,0x3000+i) == ([0x403000+i] if q>=16384 else []) for i in range(len(payload)))
        assert all(aliases(elected,len(raw)+i) == [0x400000+len(raw)+i] for i in range(len(payload)))
        assert all(not aliases(elected,n) for n in range(pos,pos+65536))
        assert va//q*q not in elected
    for move_strings in [False,True]:
        b = bytearray(raw)
        b[spare:spare+32] = raw[last:last+32]
        b[last:last+32] = struct.pack(order+"8I",1,pos,va,va,len(payload),len(payload),4,65536)
        b[pos:pos+len(payload)] = payload
        changes = [(pool+12,va),(pool+16,pos),(pool+20,len(payload)),(read(symbols+16)+8*16+4,va),
                   (0x1e4,va),(0x1f4,len(payload)),(0x288,29),(0x28c,read(pool+20))]
        if move_strings:
            n = read(strings+20)
            dest = pos+len(payload)
            assert n==586 and read(strings+4)==3 and read(strings+8)&2==0 and read(strings+32)==1
            b[dest:dest+n] = raw[read(strings+16):read(strings+16)+n]
            changes.append((strings+16,dest))
        for p,v in changes:
            word.pack_into(b,p,v)
        assert sum(i!=j for i,j in zip(raw,b,strict=True)) == (727 if move_strings else 184)
        assert sum(i!=j for i,j in zip(raw[spare:last+32],b[spare:last+32],strict=True)) == 20
        for q in WORLDS:
            old, new = pages(raw,order,q), pages(b,order,q)
            assert old.items() <= new.items()
            assert all(aliases(new,pos+i)==[va+i] for i in range(len(payload)))
        file = work/("fresh-page-moved-strings" if move_strings else "fresh-page")
        file.write_bytes(b)
        file.chmod(0o755)
        yield file


def byte_probe(file, target, va, order):
    """The two copies run the same load at main, including probes of originally absent addresses."""
    b = bytearray(file.read_bytes())
    for i, op in enumerate([0x3c080000+((va+0x8000)>>16), 0x91020000+(va&0xffff), 0, 0x03e00008, 0]):
        struct.pack_into(order+"I", b, 0x510+4*i, op)
    target.write_bytes(b)
    target.chmod(0o755)
