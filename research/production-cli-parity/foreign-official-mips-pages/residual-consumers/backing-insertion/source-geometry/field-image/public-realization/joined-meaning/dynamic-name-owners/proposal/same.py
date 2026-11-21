from pathlib import Path
import struct
def layout(data):
    tab=struct.unpack_from('<I',data,28)[0]
    step,n=struct.unpack_from('<HH',data,42)
    progs=[struct.unpack_from('<IIIIIIII',data,tab+i*step) for i in range(n)]
    off,=[x[1] for x in progs if x[0]==2]
    rows=[]
    while True:
        t,v=struct.unpack_from('<II',data,off)
        if not t: break
        rows.append((t,v,off)); off+=8
    va,=[v for t,v,p in rows if t==5]
    pool,=[x[1]+va-x[2] for x in progs if x[0]==1 and x[2]<=va<x[2]+x[4]]
    return pool,rows
def make(data):
    pool,rows=layout(data)
    field,=[p+4 for t,v,p in rows if t==0x7ffffffd]
    index,=[v for t,v,p in rows if t==15]
    needed=next(v for t,v,p in rows if t==1)
    assert data[pool+needed:pool+needed+10]==b'libbar.so\0'
    suffix=needed+7
    assert data[pool+suffix:pool+suffix+3]==b'so\0'
    for label,x in [('same-index',index),('other-index',suffix)]:
        b=bytearray(data);b[pool+index:pool+index+3]=b'so\0';struct.pack_into('<I',b,field,x);yield label,b
if __name__=='__main__':
    for label,b in make(Path('provider.elf.prepared.shared').read_bytes()):Path(label).write_bytes(b)
