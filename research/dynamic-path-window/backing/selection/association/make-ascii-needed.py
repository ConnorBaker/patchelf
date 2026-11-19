"""Construct the printable NEEDED control on the hash-pinned linked-pool fixture."""
import hashlib,struct,sys
from pathlib import Path
source,target=map(Path,sys.argv[1:])
data=bytearray(source.read_bytes())
assert hashlib.sha256(data).hexdigest()=='e9436ef76b26ee83ab7058b32285718370ed1c7cf826e28bd82b35c9c377943e'
ph,sh=struct.unpack_from('<QQ',data,32)
headers=[struct.unpack_from('<II6Q',data,ph+56*i) for i in range(struct.unpack_from('<H',data,56)[0])]
note,=[i for i,r in enumerate(headers) if r[0]==4]
dyn,=[r for r in headers if r[0]==2]
pool,=struct.unpack_from('<Q',data,sh+4*64+24)
at=ph+56*note+24  # ELF64 p_paddr
data[at:at+8]=b'libx.so\0'
for q in range(dyn[2],dyn[2]+dyn[5],16):
 if struct.unpack_from('<Q',data,q)[0]==1:struct.pack_into('<Q',data,q+8,at-pool)
target.write_bytes(data)
