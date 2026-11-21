"""Check source-local same-table index substitution against three actual normal replacement files."""
import hashlib
import struct
import sys
from pathlib import Path

def predict(src, old, new):
    u32=lambda b,o: struct.unpack_from("<I",b,o)[0]
    phoff=u32(src,28)
    phnum=struct.unpack_from("<H",src,44)[0]
    programs=[struct.unpack_from("<8I",src,phoff+i*32) for i in range(phnum)]
    dyn,=[p for p in programs if p[0]==2]
    rw,=[p for p in programs if p[0]==1 and p[6]==6 and p[1]<dyn[1]
         and p[1]+p[4]==dyn[1]+dyn[4] and p[2]+dyn[1]-p[1]==dyn[2]]
    def backed(va):
        owners=[p for p in programs if p[0]==1 and p[2]<=va<p[2]+p[4]]
        p,=owners
        return p[1]+va-p[2]
    out=bytearray(src)
    fields=[]
    for start,end in [(rw[1],dyn[1]),(dyn[1],dyn[1]+dyn[4])]:
        rows=[]
        for off in range(start,end-7,8):
            tag,value=struct.unpack_from("<II",src,off)
            if not tag:break
            rows.append((tag,value,off))
        else: raise ValueError("no terminator")
        tab=[v for t,v,_ in rows if t==5][-1]
        def spelling(i):
            k=backed(tab+i)
            return src[k:src.index(0,k)]
        dest=next(v for t,v,_ in rows if t==1 and spelling(v)==new)
        for t,i,o in rows:
            if t==1 and spelling(i)==old:
                struct.pack_into("<I",out,o+4,dest)
                fields.append((hex(o+4),i,dest))
    return bytes(out),fields
for filename in sys.argv[1:]:
    path=Path(filename)
    before=path.read_bytes()
    result,fields=predict(before,b"libfoo.so",b"libbar.so")
    assert result==Path(filename+"-replace").read_bytes()
    print(filename,fields,hashlib.sha256(result).hexdigest())
