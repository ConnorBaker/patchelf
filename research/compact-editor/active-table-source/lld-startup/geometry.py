"""Two placements for the upstream LLD version fixture on ELF64 little-endian AArch64."""
import struct

Q = struct.Struct("<Q")
PH = struct.Struct("<IIQQQQQQ")
SH = struct.Struct("<IIQQQQIIQQ")
DYN = struct.Struct("<QQ")
NULL, GNU_RELRO = 0, 0x6474e552
PAGES = (4096, 8192, 16384, 32768, 65536)


def directory(src):
    assert src[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<HH", src, 16) == (2, 183)
    phoff, shoff = struct.unpack_from("<QQ", src, 32)
    pw, pn, sw, sn = struct.unpack_from("<4H", src, 54)
    assert (pw, sw) == (PH.size, SH.size)
    def table(at, n, codec):
        return [(i, list(codec.unpack_from(src, at+i*codec.size))) for i in range(n)]
    return phoff, shoff, table(phoff, pn, PH), table(shoff, sn, SH)


def structure(src):
    phoff, shoff, ps, ss = directory(src)
    (di, d), = [(i,p) for i,p in ps if p[0] == 2]
    (li, l), = [(i,p) for i,p in ps if p[0] == 1 and p[2] <= d[2] and d[2]+d[5] <= p[2]+p[5]]
    (ri, relro), = [(i,p) for i,p in ps if p[0] == GNU_RELRO]
    assert d[1] == l[1] == 6 and d[5] == d[6] and l[3]+d[2]-l[2] == d[3]
    assert relro[2:7] == l[2:7]
    words = list(DYN.iter_unpack(src[d[2]:d[2]+d[5]]))
    assert words[-1] == (0, 0) and all(k for k,_ in words[:-1])
    tags = dict(words)
    assert len(tags) == len(words) and 29 not in tags and 15 not in tags
    return phoff, shoff, ps, ss, di, d, li, l, ri, relro, words


def reserve(src, keep_debug):
    phoff, shoff, ps, ss, di, d, li, l, ri, relro, words = structure(src)
    # The appended copy carries the same rounded prefix on every supported page.
    align = max(max(PAGES), l[7])
    old = l[2]//align*align
    replica = (len(src)+align-1)//align*align
    delta = replica-old
    total = d[5]+DYN.size
    if keep_debug:
        # Original FINI_ARRAY and INIT_ARRAY together occupy exactly one row.
        assert d[2] == l[2]+DYN.size
        target, start = d[2]-DYN.size, l[2]-DYN.size
        arrays = {key: addr for key,addr in words if key in (25,26)}
        assert set(arrays.values()) == {l[3], l[3]+8}
        assert all(dict(words)[size] == 8 for size in (27,28))
    else:
        target = start = (l[2]-total)//d[7]*d[7]
    assert old <= start and all((l[3]-(l[2]-start))//q == l[3]//q for q in PAGES)
    out = bytearray(src+bytes(replica-len(src))+src[old:l[2]+l[5]])
    gap = l[2]-start
    adjustments = {}
    if keep_debug:
        out[start+delta:start+delta+DYN.size] = src[l[2]:l[2]+DYN.size]
        words = [(tag, val-DYN.size if tag in (25,26) else val) for tag,val in words]
    out[target+delta:target+delta+total] = b"".join(DYN.pack(*word) for word in words)+bytes(DYN.size)
    for i, p in ps:
        p = p.copy()
        if i == li:
            p[2], p[3], p[4], p[5], p[6] = start+delta, p[3]-gap, p[4]-gap, p[5]+gap, p[6]+gap
        elif i == di:
            p[2], p[3], p[4] = target+delta, p[3]+target-p[2], p[4]+target-p[2]
            p[5] = p[6] = total
        elif i == ri:
            p[2] += delta
        else:
            continue
        PH.pack_into(out, phoff+i*PH.size, *p)
    for i,p in ss:
        if not p[2]&2 or not l[3] <= p[3] < l[3]+l[6]:
            continue
        before = p[3]
        if p[1] == 6:
            assert (p[3],p[4],p[5]) == (d[3],d[2],d[5])
            p[3], p[4], p[5] = p[3]+target-p[4], target+delta, total
        elif keep_debug and p[1] in (14,15):
            assert p[5] == 8 and p[3] in arrays.values()
            p[3] -= DYN.size
            p[4] += delta-DYN.size
        else:
            p[4] += delta
        if p[3] != before:
            adjustments[i] = p[3]-before
        SH.pack_into(out, shoff+i*SH.size, *p)
    for _,p in ss:
        if p[1] not in (2,11):
            continue
        assert p[9] == 24
        for j in range(p[4],p[4]+p[5],p[9]):
            ndx, = struct.unpack_from("<H",out,j+6)
            if ndx in adjustments:
                # This fixture has only local anchors on these moved sections.
                assert out[j+4] >> 4 == 0
                Q.pack_into(out,j+8,Q.unpack_from(out,j+8)[0]+adjustments[ndx])
    return bytes(out)
