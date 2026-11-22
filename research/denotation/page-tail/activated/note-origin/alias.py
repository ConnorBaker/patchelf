"""Make a second, fully backed NOTE whose descriptor is the enrolled RPATH spelling."""
from pathlib import Path
import struct
import sys


def source(original, packed):
    data = bytearray(original)
    table, = struct.unpack_from("<Q", data, 40)
    old = 0x138
    pool = 0x5a3 if packed else 0x5a0
    offset = 29 if packed else 44
    section, = [s for s in range(table, table+64*11, 64)
                if struct.unpack_from("<I",data,s+4)==(3,) and struct.unpack_from("<Q",data,s+24)==(old,)]
    data[pool:pool+offset] = data[old:old+offset]
    start = pool+offset
    struct.pack_into("<III4s16s", data, start, 4, 16, 0x3456, b"PKG\0", b"/original/long\0")
    struct.pack_into("<QQQ", data, section+16, 0x400000+pool, pool, offset+32)
    values = {15: offset+16, 5: 0x400000+pool, 10: offset+32}
    for pos in range(0x198,0x198+10*16,16):
        tag, = struct.unpack_from("<Q",data,pos)
        if tag in values:
            struct.pack_into("<Q",data,pos+8,values[tag])
    struct.pack_into("<H",data,56,4)
    struct.pack_into("<IIQQQQQQ",data,0x600+3*56,4,4,start,0x400000+start,0x400000+start,32,32,4)
    return data


if __name__ == "__main__":
    inp, out, kind = sys.argv[1:]
    assert kind in ("packed","room")
    path = Path(out)
    path.write_bytes(source(Path(inp).read_bytes(),kind == "packed"))
    path.chmod(0o700)
