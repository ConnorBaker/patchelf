from pathlib import Path
import struct
def generate(d):
 old=(d/'watched').read_bytes()
 for operation in ['soname','path']:
  for st in [8,16,0,15]:
   b=bytearray(old);b[328:336]=b'sampled\0';struct.pack_into('<I',b,0xf0+48,st)
   if operation=='path':
    struct.pack_into('<Q',b,416,29);struct.pack_into('<Q',b,448,16)
   (d/f'{operation}-{st}').write_bytes(b)
 # Distinct equal pool for only the declared DYNSYM; its table has own entries.
 # The mapped dynamic role continues to read original symbol field 8 and original pool.
 for detached in [False,True]:
  b=bytearray((d/'soname-8').read_bytes()); base=0x2d0; n=11
  b.extend(bytes((-len(b))%8)); alt=len(b)
  pool=b[312:356];b.extend(pool)
  b.extend(bytes((-len(b))%8)); sym=len(b);table=bytearray(b[240:312]);struct.pack_into('<I',table,48,16);b.extend(table)
  # Append STRTAB declaration in vacant source trailer following old SHT.
  struct.pack_into('<H',b,60,n+1)
  struct.pack_into('<IIQQQQIIQQ',b,base+64*n,0,3,0,0,alt,len(pool),0,0,1,0)
  struct.pack_into('<Q',b,base+64*3+24,sym)
  struct.pack_into('<I',b,base+64*3+40,n if detached else 4)
  (d/('separate' if detached else 'same')).write_bytes(b)

  struct.pack_into('<QQ',b,base+3*64+8,0,0)
  (d/('separate-unallocated' if detached else 'same-unallocated')).write_bytes(b)
