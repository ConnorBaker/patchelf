import hashlib
import struct
from pathlib import Path
b=bytearray(Path('source.so').read_bytes())
assert hashlib.sha256(b).hexdigest() == '4fe9c8c8dddbb3b6b9d321d2804f3d000a69395071697d67f65d654077831360'
sh,=struct.unpack_from('<Q',b,40)
w,n=struct.unpack_from('<HH',b,58)
secs=[struct.unpack_from('<II4QII2Q',b,sh+i*w) for i in range(n)]
si,= [i for i,s in enumerate(secs) if s[1]==0x6fffffff]
ver=secs[si]
def symbols(s):
    strings=secs[s[6]]
    for j in range(s[5]//s[9]):
        off=s[4]+j*s[9]
        name,=struct.unpack_from('<I',b,off)
        start=strings[4]+name
        yield b[start:b.index(0,start)].decode(),off,j
dyn,=[s for s in secs if s[1]==11]
(_,_,api),=[v for v in symbols(dyn) if v[0]=='api']
for label,delta in [('alias',0),('adjacent',2)]:
    c=bytearray(b)
    for s in secs:
        if s[1] not in [11,2]:continue
        (_,loc,_),=[v for v in symbols(s) if v[0]=='second_need']
        c[loc+4]=0x11
        struct.pack_into('<HQQ',c,loc+6,si,ver[3]+api*2+delta,2)
    with Path(label+'.so').open('xb') as out:
        out.write(c)

# Separate the mapped symbol table while leaving both named symbol tables untouched.
runtime = bytearray(b)
ph, = struct.unpack_from('<Q',runtime,32)
segments = [struct.unpack_from('<II6Q',runtime,ph+i*56) for i in range(struct.unpack_from('<H',runtime,56)[0])]
dynamic, = [s for s in segments if s[0] == 2]
for field in range(dynamic[2],dynamic[2]+dynamic[5],16):
    tag,oldaddr = struct.unpack_from('<QQ',runtime,field)
    if tag==6: break
assert tag==6 and oldaddr==0x240
runtime[0x480:0x4f8]=Path('alias.so').read_bytes()[0x240:0x2b8]
struct.pack_into('<QQ',runtime,ph+32,0x4f8,0x4f8)
struct.pack_into('<Q',runtime,field+8,0x480)
with Path('runtime-only.so').open('xb') as out:
    out.write(runtime)
