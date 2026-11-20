from pathlib import Path
import struct
def headers(data):
    offset,=struct.unpack_from('<Q',data,40)
    stride,count=struct.unpack_from('<HH',data,58)
    return offset,stride,count
def move_sht(data):
    offset,stride,count=headers(data)
    size=len(data)
    new=(size+7)//8*8
    copy=bytearray(data+bytes(new-size)+data[offset:offset+stride*count])
    struct.pack_into('<Q',copy,40,new)
    return bytes(copy)
def retained_link(source,middle):
    o,s,n=headers(source)
    o2,s2,n2=headers(middle)
    assert s==s2
    t,=[i for i in range(n) if struct.unpack_from('<I',source,o+s*i+4)[0]==0x6ffffffe]
    link,=struct.unpack_from('<I',source,o+s*t+40)
    copy=bytearray(middle);copy[o2+link*s:o2+(link+1)*s]=source[o+link*s:o+(link+1)*s]
    return bytes(copy)
def wrong_count(source):
    pos,s,n=headers(source);result=bytearray(source)
    i,=[i for i in range(n) if struct.unpack_from('<I',source,pos+s*i+4)[0]==0x6ffffffe]
    struct.pack_into('<I',result,pos+s*i+44,2)
    return bytes(result)
