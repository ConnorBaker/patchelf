from pathlib import Path
import struct,sys
p=Path(sys.argv[1]);b=bytearray(p.read_bytes()); get=lambda p:struct.unpack_from('<I',b,p)[0]
secs=[struct.unpack_from('<10I',b,get(32)+40*i) for i in range(struct.unpack_from('<H',b,48)[0])]
dyn=next(h for h in secs if h[1]==11); strings=secs[dyn[6]];buckets=next(h[4] for h in secs if h[1]==5)
assert b.count(b'abcdef\0')>=1
b=b.replace(b'abcdef\0',b'ELF\x01\x01\x01\0')
n,nchain=struct.unpack_from('<II',b,buckets); heads=[0]*n; chains=[0]*nchain
for i in range(1,nchain):
    off=strings[4]+get(dyn[4]+16*i);name=b[off:b.index(0,off)];h=0
    for c in name:
        h=(h<<4)+c;g=h & 0xf0000000; h=(h^(g>>24)) & ~g
    k=h%n;chains[i]=heads[k];heads[k]=i
struct.pack_into('<'+'I'*(n+nchain),b,buckets+8,*heads,*chains);p.write_bytes(b)
