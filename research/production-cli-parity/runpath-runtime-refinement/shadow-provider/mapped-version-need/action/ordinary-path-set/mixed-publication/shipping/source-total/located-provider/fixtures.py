"""Construct the original linked and runtime package controls from the archived one ELF."""
import struct
from pathlib import Path

def originals(original,work):
    def word(data,offset,n): struct.pack_into("<I",data,offset,n)
    raw=original.replace(b"$ORIGIN/a\0",b"$ORIGIN/b\0")
    def fixture(name,edits):
        src=bytearray(raw)
        for pos,value in edits: word(src,pos,value)
        (work/name).write_bytes(src)
        return src
    base=fixture("single",[(0x4054,8),(0x4044,42)])
    duplicate=bytearray(base)
    duplicate[0x501f:0x5025]=b"VER_2\0"
    (work/"duplicate").write_bytes(duplicate)
    equal=bytearray(base)
    sht=struct.unpack_from("<I",equal,32)[0]
    word(equal,sht+40+20,64)
    word(equal,0x3f88,64)
    equal[0x1000:0x1040]=equal[0x5000:0x5040]
    (work/"single-equal").write_bytes(equal)
    for name,rows in [("occupied-equal",[(14,31),(0x6ffffefb,42),(0x6ffffefa,8),(0x6ffffefc,52),(0x7ffffffd,58)]),
                      ("held-equal",[(14,8),(1,31),(1,42),(1,52),(1,58)])]:
        held=bytearray(equal)
        for i,(tag,index) in enumerate(rows,14): struct.pack_into("<II",held,0x3f54+8*i,tag,index)
        (work/name).write_bytes(held)
    fixture("both-b",[])
    fixture("busy",[(0x4064,31)])
    fixture("allbusy",[(0x4064,31),(0x4054,8)])
    fixture("dynbusy",[(0x1c4,29)])
    fixture("hold4",[(0x4064,31),(0x4054,8),(0x4044,42)])
    return "single,duplicate,single-equal,occupied-equal,held-equal,both-b,busy,allbusy,dynbusy,hold4"
