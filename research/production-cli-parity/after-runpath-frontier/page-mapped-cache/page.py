"""Place a PT_NOTE in one nominal LOAD, with another LOAD later in the same virtual page."""
import struct
def fixture(data,remap=True,delta=0x100):
    b=bytearray(data)
    ph=struct.unpack_from('<Q',b,32)[0]
    size,count=struct.unpack_from('<HH',b,54)
    layout='<II6Q'
    ps=[list(struct.unpack_from(layout,b,ph+i*size)) for i in range(count)]
    assert count==10 and ps[6][:4]==[1,4,0x20000,0x30000]
    assert ps[7][0]==4 and ps[2][0]==0x6474e550
    width=ps[7][6]
    assert width==0xd4
    first=0x16000
    second=0x26000
    va=0x36000
    assert not any(b[first:first+width]) and not any(b[second:second+width])
    b[second:second+width]=b[0x20000:0x20000+width]
    for p in ps[6:8]:
        p[2:5]=[first,va,va]
    extra=[1,4,(second if remap else first)+delta,va+delta,va+delta,1,1,0x10000]
    # Drop GNU_EH_FRAME to keep the PHT length fixed. Keep LOADs in ascending virtual order.
    ps=ps[:2]+ps[3:8]+[extra]+ps[8:]
    for i,p in enumerate(ps):struct.pack_into(layout,b,ph+size*i,*p)
    sh=struct.unpack_from('<Q',b,40)[0]
    ent=struct.unpack_from('<H',b,58)[0]
    base=sh+13*ent
    assert struct.unpack_from('<Q',b,base+24)[0]==0x20000
    # The retained file-only section carries the second file-page data.
    struct.pack_into('<QQQ',b,base+8,0,0,second)
    return bytes(b)
