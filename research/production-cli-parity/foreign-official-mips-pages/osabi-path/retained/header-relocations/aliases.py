from pathlib import Path
import struct
import sys

def create(source, directory):
    raw = source.read_bytes()
    ph = struct.unpack_from("<I", raw, 28)[0]
    n = struct.unpack_from("<H", raw, 44)[0]
    programs = [struct.unpack_from("<8I",raw,ph+32*i) for i in range(n)]
    dyn, = (p for p in programs if p[0] == 2)
    lengths = []
    pointers = []
    for i in range(dyn[1],dyn[1]+dyn[4],8):
        tag, value = struct.unpack_from("<II",raw,i)
        if tag == 0:
            break
        if tag == 18:
            lengths.append((i+4,value))
        if tag == 17:
            pointers.append((i+4,value))
    (cell, old), = pointers
    assert old == 0x4b8 and any(p[0] == 1 and p[1] == p[2] == 0 and p[4] >= 40 for p in programs)
    (length, size), = lengths
    assert size == 32
    for name, addr, n in [("rel4",4,size), ("rel8",8,size), ("one7",7,8), ("one8",8,8)]:
        data = bytearray(raw)
        struct.pack_into("<I",data,cell,addr)
        struct.pack_into("<I",data,length,n)
        (directory/name).write_bytes(data)

if __name__ == "__main__":
    create(*map(Path,sys.argv[1:]))
