import struct

def gen(b,nominal,real):
 x=bytearray(b);ph=struct.unpack_from('<I',x,28)[0];size,n=struct.unpack_from('<HH',x,42)
 ps=[struct.unpack_from('<8I',x,ph+size*i) for i in range(n)]
 assert len(ps)==11 and ps[4][0]==1 and ps[4][4:6]==(0,0) and ps[9][0]==0x6474e551
 assert bytes(x[0x1e4:0x1e8])==b'aaa\0' and bytes(x[0x21e4:0x21e8])==bytes(4)
 x[0x21e4:0x21e8]=b'aaa\0'
 struct.pack_into('<I',x,0x1e8,0x51e4)
 owner=(1,nominal+0x1e0,0x51e0,0x51e0,8,8,6,0x1000)
 later=(1,real+0x200,0x5200,0x5200,1,1,6,0x1000)
 ps=ps[:4]+[ps[5],owner,later]+ps[6:9]+[ps[10]]
 for i,z in enumerate(ps):struct.pack_into('<8I',x,ph+i*size,*z)
 return x
