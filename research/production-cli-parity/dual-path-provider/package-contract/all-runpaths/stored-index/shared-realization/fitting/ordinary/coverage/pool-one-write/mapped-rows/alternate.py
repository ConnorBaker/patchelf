"""Give the shadowed region the expected final rows, computed on the original singleton DSO."""
import struct
from pathlib import Path


def alternate(source, changed=False):
    b = bytearray(source)
    ph = struct.unpack_from('<Q',b,32)[0]
    ps = struct.unpack_from('<H',b,54)[0]
    count = struct.unpack_from('<H',b,56)[0]
    phdrs = [struct.unpack_from('<IIQQQQQQ',b,ph+i*ps) for i in range(count)]
    rx, = [p for p in phdrs if p[:2] == (1,5)]
    dynamic, = [p for p in phdrs if p[0] == 2]
    old, va, width = dynamic[2], dynamic[3], dynamic[5]
    shadow = rx[2] + va-rx[3]
    assert old != shadow and b[shadow:shadow+width] == bytes(width)
    data = bytearray(b[old:old+width])
    active = [(i,*struct.unpack_from('<QQ',data,i)) for i in range(0,width,16)]
    end = next(k for k,(_,t,v) in enumerate(active) if t == 0)
    active = active[:end]
    size, = [v for _,t,v in active if t == 10]
    assert sum(t in (15,29) for _,t,_ in active)==1
    for i,t,v in active:
        if t in (15,29):
            struct.pack_into('<QQ',data,i,15,size)
        elif t == 5:
            struct.pack_into('<Q',data,i+8,rx[3]+rx[5])
        elif t == 10:
            struct.pack_into('<Q',data,i+8,size+len(b'$ORIGIN/../lib\0'))
    if changed:
        i, = [i for i,t,_ in active if t == 5]
        struct.pack_into('<Q',data,i+8,rx[3]+rx[5]+1)
    b[shadow:shadow+width] = data
    return bytes(b)


if __name__ == "__main__":
    import sys
    src = Path(sys.argv[1]).read_bytes()
    Path(sys.argv[2]).write_bytes(alternate(src))
    Path(sys.argv[3]).write_bytes(alternate(src,True))
