import ctypes as c
import json
from pathlib import Path
import sys
lib = c.CDLL(str(Path(sys.argv[1]).resolve()))
class Dynamic(c.Structure):
    _fields_ = [('tag',c.c_int64),('value',c.c_uint64)]
class LinkMap(c.Structure):
    _fields_ = [('base',c.c_size_t),('name',c.c_char_p),('dynamic',c.POINTER(Dynamic))]
system = c.CDLL(None)
system.dlinfo.argtypes = [c.c_void_p,c.c_int,c.POINTER(c.POINTER(LinkMap))]
m = c.POINTER(LinkMap)()
assert system.dlinfo(lib._handle,2,c.byref(m)) == 0
world=m.contents
rows={}
for i in range(128):
    d=world.dynamic[i]
    if d.tag==0: break
    rows[d.tag]=d.value
else: raise RuntimeError('unterminated DYNAMIC')
def readable(p,n):
    for line in Path('/proc/self/maps').read_text().splitlines():
        span,perm,*_=line.split()
        if perm.startswith('r'):
            lo,hi=(int(v,16) for v in span.split('-'))
            if lo<=p and p+n<=hi:return True
    return False
def pointer(v,n):
    for p in [v,world.base+v]:
        if readable(p,n):return p
    raise RuntimeError('unmapped pointer')
pool=c.string_at(pointer(rows[5],rows[10]),rows[10])
ver=c.c_uint32.from_address(pointer(rows[0x6ffffffe],8)+4).value
indexes=[rows[1],rows[14],ver,rows[29]]
objects=[c.c_uint16.in_dll(lib,k) for k in ['seen_needed','seen_soname','seen_version','seen_path']]
data=dict(file=sys.argv[1],result=lib.call(),size=Path(sys.argv[1]).stat().st_size,pool=len(pool),dynamic=c.addressof(world.dynamic.contents)-world.base,index=indexes,words=[x.value for x in objects],offsets=[c.addressof(x)-world.base for x in objects],names=[pool[i:pool.index(0,i)].decode() for i in indexes])
print(json.dumps(data))
