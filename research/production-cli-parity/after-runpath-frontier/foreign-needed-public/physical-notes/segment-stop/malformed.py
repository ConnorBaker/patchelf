"""Make and check short NOTE segments from the real PPC64BE fixture.
Reuse the public command/certificate and process comparison from the page runner.
"""
import struct
def malformed(data, when, field):
    src=bytearray(data)
    ph=struct.unpack_from(">Q",src,32)[0]
    stride=struct.unpack_from(">H",src,54)[0]
    def row(index):
        return list(struct.unpack_from(">II6Q",src,ph+index*stride))
    def put(index,fields):
        struct.pack_into(">II6Q",src,ph+index*stride,*fields)
    note=row(8)
    assert note[0]==4 and row(3)[0]==0x6474e550
    where=note[2]
    if when=="before":
        first=row(3);first[0]=4;first[5]=first[6]=12
        where=first[2]; put(3,first)
    if when=="after":
        where+=note[5]
        for i in (7,8):
            r=row(i);r[5]+=12;r[6]+=12;put(i,r)
    struct.pack_into(">III",src,where,*([0xffffffff,0,0] if field=="name" else [0,0xffffffff,0]))
    return bytes(src)
