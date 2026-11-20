import struct,hashlib,json,sys
from pathlib import Path
def inspect(p):
    bs=p.read_bytes();U=lambda f,o:struct.unpack_from('<'+f,bs,o)
    assert bs[:6]==b'\x7fELF\x02\x01'
    pht,=U('Q',32); ent,n = U('HH',54)
    segments=[U('II6Q',pht+i*ent) for i in range(n)]
    table,=[h for h in segments if h[0]==2]
    rows={}
    for i in range(table[2],table[2]+table[5],16):
        k,v=U('QQ',i)
        if k==0:break
        rows[k]=v
    va,extent,idx=rows[5],rows[10],rows[29]
    h,=[h for h in segments if h[0]==1 and h[3]<=va and va+extent<=h[3]+h[5]]
    start=h[2]+va-h[3]; p=bs.index(0,start+idx,start+extent)
    return dict(index=idx,pool_at=start,size=extent,path=bs[start+idx:p].decode())
if __name__=='__main__':
    original=Path(sys.argv[1]); record={}
    old=inspect(original)['path'].encode()
    for arg in sys.argv[1:]:
        f=Path(arg); b=f.read_bytes(); m=inspect(f); del m['path']
        record[f.name]=m|{'wholeFileSha256':hashlib.sha256(b).hexdigest(),'originalPathOccurrences':b.count(old)}
    print(json.dumps(record,indent=2))
