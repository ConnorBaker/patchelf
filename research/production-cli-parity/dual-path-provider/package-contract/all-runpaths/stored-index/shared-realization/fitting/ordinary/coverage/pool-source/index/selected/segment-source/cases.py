import struct
from pathlib import Path
def segment_cases(src):
    u=lambda b,o:struct.unpack_from('<Q',b,o)[0]
    w=lambda b,o,v:struct.pack_into('<Q',b,o,v)
    base=64+56*4; dyn=64+56*2
    assert struct.unpack_from('<I',src,base)[0]==0x6474e551 and struct.unpack_from('<I',src,dyn)[0]==2
    pos=src.rindex(b'.comment\0'); sec=u(src,40)+23*64
    assert src[pos:pos+9]==b'.comment\0' and u(src,sec+24)==1048680
    a=bytearray(src)
    a[pos:pos+9]=b'.interp\0\0'
    loc=u(src,sec+24)
    struct.pack_into('<IIQQQQQQ',a,base,3,4,loc,loc,loc,1,1,1)
    yield 'interp-aliased',a.copy()
    w(a,base+8,loc+1)
    yield 'interp-shifted',a.copy()
    a=bytearray(src); a[base:base+56]=a[dyn:dyn+56]
    yield 'second-dynamic',a.copy()
    w(a,base+8,u(src,dyn+8)+1)
    yield 'second-dynamic-shifted',a.copy()
    a=bytearray(src); w(a,64+56+16,u(src,64+56+16)+1)
    yield 'load-incongruent',a.copy()
    a=bytearray(src)
    a[pos:pos+9]=b'.interp\0\0'
    struct.pack_into('<IIQQQQQQ',a,base,3,4,loc+1,loc,loc,1,1,1)
    w(a,sec+24,loc+1)
    yield 'interp-together',a
    a=bytearray(src); w(a,64+56+16,u(src,64+56+16)+u(src,64+56+48))
    yield 'load-add-alignment',a
    a=bytearray(src); w(a,64+56+24,u(src,64+56+24)+1)
    yield 'unread-paddr',a
