import hashlib
import struct
from pathlib import Path

ORIGINAL = "3c374a99c754c3d0e3e986bbd7fb35cbab4bd473efdd340fb1b5c8e919ec6adc"
RUNTIME = b"libboth.so"
LINKED = b"libother.so"
OLD = 200
PATH_WORD = 0xfdc8 + 13*16 + 8
NEEDED_WORD = 0xfdc8 + 8

def image(source, kind):
    assert hashlib.sha256(source).hexdigest() == ORIGINAL
    data = bytearray(source)
    sections, = struct.unpack_from("<Q", data, 40)
    def word(position, value, fmt="<Q"):
        struct.pack_into(fmt, data, position, value)
    def put(pool, at, name):
        pool[at:at + len(name)+1] = name + b"\0"
    existing = source[0x3a0:0x3a0+183]
    rt, sh = bytearray(544), bytearray(496)
    for pool, old in [(rt,RUNTIME),(sh,LINKED)]:
        pool[:len(existing)] = existing
        put(pool,OLD,old)
    for at in [224,456,512]:
        put(rt,at,RUNTIME+b":x")
    matches = {"split":[225,456], "both":[224,456], "watch":[224,456],
               "strict":[224], "none":[225,457]}[kind]
    for at in matches:
        put(sh,at,LINKED+b":x")
    assert not any(data[0x1000:0x1000+len(rt)])
    data[0x1000:0x1000+len(rt)] = rt
    linked_offset = len(data)
    data.extend(sh)
    # Extend the first PT_LOAD into its file padding. Keep both section intervals disjoint.
    for field in [32,40]:
        word(64+2*56+field,0x1000+len(rt))
    for field,val in [(16,0x1000),(24,0x1000),(32,len(rt))]:
        word(sections + 5*64 + field,val)
    for field,val in [(8,0),(16,0),(24,linked_offset),(32,len(sh)),(56,0)]:
        word(sections + 24*64 + field,val)
    word(sections+24*64+4,3,"<I")
    word(sections+20*64+40,24,"<I")
    word(NEEDED_WORD,OLD)
    word(PATH_WORD-8,29)
    word(PATH_WORD,OLD)
    word(0xfdc8+9*16+8,0x1000)
    word(0xfdc8+11*16+8,len(rt))
    if kind in ["watch","strict"]:
        for ordinal, field_at in [(47,PATH_WORD),(50,NEEDED_WORD)]:
            sym = 0x10040 + ordinal*24
            assert data[sym+4] == 1
            struct.pack_into("<HQQ",data,sym+6,20,0x10000+field_at,1)
    return bytes(data)

if __name__ == "__main__":
    import sys
    dest = Path(sys.argv[1])
    for kind in ["split","both","none","watch","strict"]:
        (dest/kind).write_bytes(image((dest/"caller").read_bytes(),kind))
