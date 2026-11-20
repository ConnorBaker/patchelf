"""Counterfactual physical relocation of a single GNU-linked RW LOAD, without a path edit."""
import ctypes as C
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

def native(path):
    h = C.CDLL(str(path.resolve()))
    lm = C.c_void_p()
    rt = C.CDLL(None)
    assert rt.dlinfo(C.c_void_p(h._handle),2,C.byref(lm)) == 0
    base = C.c_size_t.from_address(lm.value).value
    address = base + 0x1f123
    lines = Path('/proc/self/maps').read_text().splitlines()
    mapping, = [ln for ln in lines if int(ln.split('-')[0],16) <= address < int(ln.split()[0].split('-')[1],16)]
    print(json.dumps([C.c_ubyte.from_address(address).value,mapping.split()[1],int(mapping.split()[2],16)]))

if sys.argv[1]=='--native':
    native(Path(sys.argv[2]))
    sys.exit()

src,observer,out = map(Path,sys.argv[1:])
raw = src.read_bytes()
pht = struct.unpack_from('<Q',raw,32)[0]
ents,num=struct.unpack_from('<HH',raw,54)
rows = [(p, struct.unpack_from('<II6Q',raw,p)) for p in range(pht,pht+ents*num,ents)]
shoff = struct.unpack_from('<Q',raw,40)[0]
se,ns = struct.unpack_from('<HH',raw,58)
rw, = [row for _,row in rows if row[:2]==(1,6)]
_,_,old,va,_,sz,msz,align=rw
assert (old,va,sz,msz,align)==(0xff18,0x1ff18,0xe8,0xe8,65536)
assert any(row[0]==0x60000042 for _,row in rows)
delta=0x20000
pages = (4096,16384,65536)
summary = {}
for mark in (False,True):
    source=bytearray(raw)
    if mark:
        for off,byte in [(0xf123,0xa5),(0xc321,0x6d)]: source[off]=byte
    for label,budget in [('source',None),('nominal',0),('page4k',4096),('page16k',16384),('page64k',65536)]:
        outbytes=bytearray(source)
        if budget is not None:
            first=old//budget*budget if budget else old
            outbytes.extend(bytes(old+delta+sz-len(outbytes)))
            outbytes[first+delta:old+delta+sz] = source[first:old+sz]
            for p,row in rows:
                # Opaque header explicitly continues reading original file byte.
                if row[0] in (1,2,0x6474e552) and row[2]==old:
                    struct.pack_into('<Q',outbytes,p+8,old+delta)
            for p in range(shoff,shoff+se*ns,se):
                addr,off=struct.unpack_from('<QQ',source,p+16)
                if va<=addr<va+sz and old<=off<old+sz:
                    struct.pack_into('<Q',outbytes,p+24,off+delta)
        path=out/f'{"marked" if mark else "original"}-{label}.so'
        path.write_bytes(outbytes)
        reads=list(map(int,subprocess.check_output([str(observer.resolve()),str(path.resolve())]).split()))
        phys = 0 if label=='source' else delta
        diff={}
        for pg in pages:
            start=old//pg*pg
            a,b=source[start:old],outbytes[start+phys:old+phys]
            diff[pg]=sum(x!=y for x,y in zip(a,b,strict=True))
        summary[path.name]=dict(sha256=hashlib.sha256(outbytes).hexdigest(),prefixMismatch=diff,
            native=json.loads(subprocess.check_output([sys.executable,__file__,'--native',str(path)])),got=reads)
print(json.dumps(summary,indent=2))
