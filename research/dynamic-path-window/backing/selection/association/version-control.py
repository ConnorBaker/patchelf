"""Move only a version-needed file name into the printable header bytes."""
import hashlib,struct,sys
from pathlib import Path
alias,ascii_source,out=map(Path,sys.argv[1:])
old=alias.read_bytes()
assert hashlib.sha256(old).hexdigest()=='e9436ef76b26ee83ab7058b32285718370ed1c7cf826e28bd82b35c9c377943e'
b=bytearray(ascii_source.read_bytes())
assert hashlib.sha256(b).hexdigest()=='c785af35d89501fd09046091585ac9b1a1288134e29400bbe5f09a89cbe53d20'
sh,=struct.unpack_from('<Q',b,40)
sections=[struct.unpack_from('<II4QII2Q',b,sh+64*i) for i in range(struct.unpack_from('<H',b,60)[0])]
dyn,=[r for r in sections if r[1]==6]
ver,=[r for r in sections if r[1]==0x6ffffffe]
needed,=[q+8 for q in range(dyn[4],dyn[4]+dyn[5],16) if struct.unpack_from('<Q',b,q)[0]==1]
idx,=struct.unpack_from('<Q',b,needed)
b[needed:needed+8]=old[needed:needed+8]
struct.pack_into('<I',b,ver[4]+4,idx)
out.write_bytes(b)
