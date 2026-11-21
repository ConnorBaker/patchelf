import struct
from pathlib import Path
from collections import Counter
def outputs(src):
    start=struct.unpack_from('<I',src,28)[0]
    n=struct.unpack_from('<H',src,44)[0]
    dp,=[p for p in range(start,start+32*n,32) if struct.unpack_from('<I',src,p)[0]==2]
    off,addr,_,sz=struct.unpack_from('<4I',src,dp+4)
    rs=list(struct.iter_unpack('<II',src[off:off+sz]))
    assert rs[-1]==(0,0) and all(k for k,_ in rs[:-1]) and rs[0][0]==rs[1][0]==1
    x,=[i for i,r in enumerate(rs) if r[0]==19]
    assert all(r[0]!=1 for r in rs[2:x])
    ordered=[rs[x],*rs[:x],*rs[x+1:]]
    cycle=list(rs);cycle[0],cycle[1],cycle[x]=rs[x],rs[0],rs[1]
    out={}
    for method,rows in [('stable',ordered),('cycle',cycle)]:
        assert Counter(rows)==Counter(rs)
        assert [r for r in rows if r[0]==1]==[r for r in rows[1:] if r[0]==1]==[r for r in rs if r[0]==1]
        b=bytearray(src);b[off:off+sz]=b''.join(struct.pack('<II',*r) for r in rows)
        out[method]=b
    return out
if __name__=='__main__':
    for k,b in outputs(Path('sparse').read_bytes()).items():
        Path(k).write_bytes(b);Path(k).chmod(0o755)
