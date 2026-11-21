"""Read the actual declared dynamic table and the mapped string-table bytes in the ELF32LE controls."""
import hashlib, json, struct, sys
from pathlib import Path
def read(p):
    b=p.read_bytes()
    assert b[:6]==b'\x7fELF\x01\x01'
    offset=struct.unpack_from('<I',b,28)[0]
    size,count=struct.unpack_from('<HH',b,42)
    programs=[struct.unpack_from('<8I',b,offset+i*size) for i in range(count)]
    dyn,=[r for r in programs if r[0]==2]
    rows=[]
    for i in range(dyn[1],dyn[1]+dyn[4],8):
        tag,idx=struct.unpack_from('<II',b,i)
        if tag==0: break
        rows.append((tag,idx))
    addr,=[n for k,n in rows if k==5]
    length,=[n for k,n in rows if k==10]
    seg,=[r for r in programs if r[0]==1 and r[2]<=addr and addr+length<=r[2]+r[4]]
    pos=seg[1]+addr-seg[2]
    pool=b[pos:pos+length]
    indices=[n for k,n in rows if k==1]
    names=[pool[n:pool.index(0,n)].decode('ascii') for n in indices]
    return dict(table=[dyn[1],dyn[2],dyn[4]],pool=[pos,addr,length],indices=indices,names=names),pool
if __name__=='__main__':
    src,dst=map(Path,sys.argv[1:]); data={}
    for fixture in ['ordinary','large','duplicate']:
        before,old=read(src/fixture)
        after,new=read(dst/(fixture+'-pair'))
        assert after['names']==['libbar.so','libfoo.so']+before['names']
        assert new==old+b'libfoo.so\x00libbar.so\x00'
        assert after['indices']==[len(old)+10,len(old)]+before['indices']
        assert after['table'][2]==before['table'][2]+16
        data[fixture]=dict(source=before,result=after)
    print(json.dumps(data,indent=2))
