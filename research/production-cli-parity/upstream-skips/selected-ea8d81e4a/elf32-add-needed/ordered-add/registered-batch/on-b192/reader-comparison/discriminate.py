from pathlib import Path
import struct,sys
d=Path(sys.argv[1]);src=(d/'ordinary').read_bytes()
u=lambda pos:struct.unpack_from('<I',src,pos)[0]
ph=[u(28)+i*32 for i in range(struct.unpack_from('<H',src,44)[0])]; dy=next(p for p in ph if u(p)==2); pos=u(dy+4)
rows={u(p):p for p in range(pos,pos+u(dy+16),8)}
def save(n,assign):
 b=bytearray(src)
 for p,v in assign:struct.pack_into('<I',b,p,v)
 (d/n).write_bytes(b)
idx=lambda tag:rows[tag]+4
save('bad-need',[(idx(1),0xfffff000)])
save('small-pool',[(idx(10),1)])
save('larger-pool',[(idx(10),u(idx(10))+1)])
save('shift-pool',[(idx(5),u(idx(5))+1)])
save('unmapped-pool',[(idx(5),0x10000000)])
load=next(p for p in ph if u(p)==1)
save('bad-roles-and-pool',[(load+8,u(load+8)+1),(idx(5),0x10000000)])
