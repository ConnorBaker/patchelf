from pathlib import Path
import struct,sys
seed,out=map(Path,sys.argv[1:]);src=bytearray(seed.read_bytes())
ph=struct.unpack_from('<I',src,28)[0];n=struct.unpack_from('<H',src,44)[0]
ps=[struct.unpack_from('<8I',src,ph+i*32) for i in range(n)]
assert n==11 and ps[8][0]==2
assert src[0x1e1:0x1e8] in (b"xx/aaa\0", b"yy/aaa\0")
src[0x1e1:0x1e3] = b"yy"
for variant in ['real-live','nominal-live','both','neither']:
 x=src.copy();x.extend(bytes(0x7000-len(x)))
 pp=ps.copy()
 pp[0]=(6,0x4034,0x4034,0x4034,32*n,32*n,4,4)
 pp=pp[:6]+[(1,0x4034,0x4034,0x4034,32*n,32*n,4,4096),(1,0x6600,0x4600,0x4600,1,1,4,4096)]+pp[6:9]
 struct.pack_into('<I',x,28,0x4034)
 for i,z in enumerate(pp):
  struct.pack_into('<8I',x,0x4034+i*32,*z)
  actual=z if z[0]!=2 else (2,0x2d00,0x2d00,0x2d00,*z[4:])
  struct.pack_into('<8I',x,0x6034+i*32,*actual)
 x[0x2d00:0x2d90]=x[0x2f70:0x3000]
 struct.pack_into('<2I',x,0x2ca0,0x3000,8)
 for table,live in [(0x2d00,variant in ['real-live','both']),(0x2f70,variant in ['nominal-live','both'])]:
  for off in range(table,table+0x90,8):
   tag,val=struct.unpack_from('<2I',x,off)
   if tag==17:struct.pack_into('<I',x,off+4,0x1e8 if live else 0x2ca0)
 f=out/variant;f.write_bytes(x);f.chmod(0o755)

 f=out/(variant+"-intervene")
 assert x[0x1e4:0x1e8] == b"aaa\0"
 x[0x1e4:0x1e8] = b"bbb\0"
 f.write_bytes(x); f.chmod(0o755)
