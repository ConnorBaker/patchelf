"""Check inactive direct values, duplicates and invalid blooms on native AArch64."""
from pathlib import Path
import importlib.util, json, struct, sys
w,orig,exe,libfile=map(lambda a:Path(a).absolute(),sys.argv[1:])
w.mkdir(exist_ok=True, parents=True)
spec=importlib.util.spec_from_file_location('first_controls',libfile); l=importlib.util.module_from_spec(spec);spec.loader.exec_module(l)
policy={16,22,24,30,0x6ffffffb}
def observe(p):
    data=p.read_bytes();_,(ds,*_)=l.elffile(p); phoff=struct.unpack_from('<Q',data,32)[0];count=struct.unpack_from('<H',data,56)[0]
    ph=next(struct.unpack_from('<IIQQQQQQ',data,phoff+56*i) for i in range(count) if struct.unpack_from('<I',data,phoff+56*i)[0]==2)
    def take(off,size):
        rows=[]
        for i in range(off,off+size,16):
            t,v=struct.unpack_from('<QQ',data,i)
            if not t: return rows
            if t in policy:rows.append((t,v))
        raise ValueError('unterminated DYNAMIC')
    return [take(ds[4],ds[5]),take(ph[2],ph[5])]
src=orig/'both-mixed'; assert src.exists()
ds=l.elffile(src)[1][0]
rows=[('flags-duplicates',[(30,8),(24,0),(30,1)]),('flags1-duplicates',[(0x6ffffffb,8),(16,0),(0x6ffffffb,1)]),('markers',[(24,13),(16,17),(22,19)]),('opaque',[(0x6000abcd,0)]),('unknown-bit',[(30,1<<30)])]
result={}
for name,words in rows:
    data=bytearray(src.read_bytes()); hole=next(i for i in range(ds[4],ds[4]+ds[5],16) if struct.unpack_from('<Q',data,i)[0]==0)
    assert hole+16*(len(words)+1)<=ds[4]+ds[5]
    for i,t in enumerate(words):struct.pack_into('<QQ',data,hole+16*i,*t)
    start=w/name; start.write_bytes(data); out=w/(name+'-out');out.write_bytes(b'SENTINEL')
    r=l.execute(exe,'--set-rpath','/example','--output',out,start)
    origin=observe(start);target=observe(out) if r['rc']==0 else None
    if target is not None: assert target==origin
    else: assert out.read_bytes()==b'SENTINEL'
    result[name]=dict(set=r,original=origin,emitted=target)
for style in ('gnu','both'):
    start=orig/(style+'-mixed');data=bytearray(start.read_bytes()); _,(ds,*_)=l.elffile(start)
    where=next(i for i in range(ds[4],ds[4]+ds[5],16) if struct.unpack_from('<Q',data,i)[0]==0x6ffffef5)
    addr=struct.unpack_from('<Q',data,where+8)[0]
    phoff=struct.unpack_from('<Q',data,32)[0];n=struct.unpack_from('<H',data,56)[0]
    ph=next(p for i in range(n) if (p:=struct.unpack_from('<II6Q',data,phoff+56*i))[0]==1 and p[3]<=addr< p[3]+p[5])
    struct.pack_into('<I',data,ph[2]+addr-ph[3]+8,3)
    start=w/(style+'-bloom3');start.write_bytes(data);out=w/(style+'-bloom3-out');out.write_bytes(b'SENTINEL')
    opened=l.execute(sys.executable,'-c','import ctypes,sys;ctypes.CDLL(sys.argv[1])',start)
    r=l.execute(exe,'--set-rpath','/example','--output',out,start)
    assert opened['rc']!=0 and r['rc']!=0 and out.read_bytes()==b'SENTINEL'
    result[start.name]=dict(glibc=opened,set=r)
(w/'ordered.json').write_text(json.dumps(result,indent=2)+'\n')
print({k:v['set']['rc'] for k,v in result.items()})
