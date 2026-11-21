from pathlib import Path
import struct
def variants(file, tag):
    data=file.read_bytes()
    ph=struct.unpack_from('<I',data,28)[0]
    stride,n=struct.unpack_from('<HH',data,42)
    off,=[struct.unpack_from('<I',data,ph+i*stride+4)[0] for i in range(n) if struct.unpack_from('<I',data,ph+i*stride)[0]==2]
    rows=[]
    while True:
        t,v=struct.unpack_from('<II',data,off)
        if t==0: break
        rows.append((t,v,off))
        off+=8
    cell,=[p for t,v,p in rows if t==0x70000012]
    path,=[v for t,v,p in rows if t==15]
    needed=next(v for t,v,p in rows if t==1)
    for k,ix in [('shared',path),('separate',needed)]:
        buf=bytearray(data); struct.pack_into('<II',buf,cell,tag,ix)
        yield k,buf
if __name__=='__main__':
    for n,tag in [('free.elf',0x6ffffefc),('provider.elf.prepared',0x7ffffffd)]:
        for k,data in variants(Path(n),tag): Path(n+'.'+k).write_bytes(data)
