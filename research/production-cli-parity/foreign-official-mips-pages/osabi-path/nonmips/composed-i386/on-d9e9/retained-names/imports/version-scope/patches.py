"""Small independent controls for the frozen upstream ELF32 i386 input."""
import struct

def version_sections(b):
    offset=struct.unpack_from("<I",b,32)[0]
    size,count=struct.unpack_from("<HH",b,46)
    ss=[struct.unpack_from("<10I",b,offset+i*size) for i in range(count)]
    vers,=[r for r in ss if r[1]==0x6fffffff]
    need,=[r for r in ss if r[1]==0x6ffffffe]
    assert vers[5]==10 and need[5]==32
    aux=need[4]+struct.unpack_from("<I",b,need[4]+8)[0]
    assert struct.unpack_from("<H",b,aux+6)[0]==2
    return vers[4],aux

def adjusted(data,edit):
    b=bytearray(data)
    ver,aux=version_sections(b)
    if edit in ('renumber','unselected','partial'):
        for n in ([1] if edit=='partial' else [1,3]):
            assert struct.unpack_from('<H',b,ver+n*2)[0]==2
            struct.pack_into('<H',b,ver+n*2,3 if edit=='renumber' else 1)
        if edit=='renumber':struct.pack_into('<H',b,aux+6,3)
    elif edit=='weak':
        struct.pack_into('<H',b,aux+4,2)
    elif edit=='wrong-hash':
        b[aux]^=1
    elif edit=='used-high':
        b[ver+3]^=128
    elif edit=='unused-cell':
        b[ver+8]^=1
    else:raise ValueError(edit)
    return bytes(b)
