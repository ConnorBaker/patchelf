import struct,sys,hashlib,json
from pathlib import Path
f,o=map(Path,sys.argv[1:3]);b=bytearray(f.read_bytes())
pht=struct.unpack_from('<Q',b,32)[0]; step,num=struct.unpack_from('<HH',b,54);progs=[struct.unpack_from('<II6Q',b,pht+i*step) for i in range(num)]
dyn,=[x for x in progs if x[0]==2]
rows=[]
for pos in range(dyn[2],dyn[2]+dyn[5],16):
 k,v=struct.unpack_from('<QQ',b,pos)
 if not k:break
 rows.append((k,v))
root,=[v for k,v in rows if k==0x6ffffff0];addr=root+2
off,=[addr-p[3]+p[2] for p in progs if p[0]==1 and p[3]<=addr and addr+2<=p[3]+p[5]]
assert struct.unpack_from('<H',b,off)[0]==2
new = {"ordinal": 3, "hidden": 0x8002}[sys.argv[3] if len(sys.argv) == 4 else "ordinal"]
struct.pack_into("<H", b, off, new)
o.write_bytes(b)
print(json.dumps({'input':hashlib.sha256(f.read_bytes()).hexdigest(),'result':hashlib.sha256(b).hexdigest(),'symbol':1,'root':root,'fileOffset':off,'prior':2,'new':new},indent=2))
