from pathlib import Path
import struct,sys,hashlib
if len(sys.argv)!=4: raise SystemExit("BASE_P0M0 OUTPUT OPERAND")
source=Path(sys.argv[1])
assert hashlib.sha256(source.read_bytes()).hexdigest()=='1a5eb4ac28acefca455befaee6c12c7c0e6ac0b0e464b5803ec34ad0f6286d61'
b=bytearray(source.read_bytes());u=lambda o:struct.unpack_from('<Q',b,o)[0]
phoff=u(32);shoff=u(40);phnum=struct.unpack_from('<H',b,56)[0]
for i in range(phnum):
 p=phoff+56*i
 if struct.unpack_from('<I',b,p)[0]==1 and u(p+8)==0:
  struct.pack_into('<QQ',b,p+32,0x351,0x351)
struct.pack_into('<I',b,phoff+3*56,0)
A=bytearray(b[0x1a0:0x1a0+81]);B=bytearray(A)
for pool in [A,B]:pool[38:]=bytes(43);pool[70:75]=b'/old\0'
A[38:46]=b'/p\0tail\0';A[46:55]=b'/p\0other\0'
B[38:46]=b'/p\0diff\0';B[46:54]=b'/p\0tail\0'
b[0x1a0:0x1a0+81]=A;b[0x300:0x300+81]=B
struct.pack_into('<Q',b,0xff10+2*16+8,0x300)
for i,(tag,value) in enumerate([(1,41),(1,49),(29,70),(0,0)],6):struct.pack_into('<QQ',b,0xff10+i*16,tag,value)
Path(sys.argv[2]).write_bytes(b)
Path(sys.argv[3]).write_bytes(b'/p\0tail')
