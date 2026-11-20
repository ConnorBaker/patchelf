import argparse, pathlib, struct
p=argparse.ArgumentParser()
p.add_argument('original',type=pathlib.Path)
p.add_argument('directory',type=pathlib.Path)
a=p.parse_args()
a.directory.mkdir()
b=bytearray(a.original.read_bytes())
sh=struct.unpack_from('<I',b,32)[0]+9*40
assert struct.unpack_from('<I',b,sh+12)[0]==0x85a0 and struct.unpack_from('<I',b,0x4004+7*16+4)[0]==0x85a4
for name,delta in [('equal',0),('different',1)]:
 c=b.copy()
 c[0x5600:0x5620]=b[0x55a0:0x55c0]
 c[0x5604]+=delta
 struct.pack_into('<II',c,sh+12,0x8600,0x1800)
 c[0x1800:0x1820]=b[0x15a0:0x15c0]
 struct.pack_into('<I',c,0x4004+7*16+4,0x8604)
 struct.pack_into('<i',c,0x2029,0x8604-0x9025)
 out=a.directory/name;out.write_bytes(c);out.chmod(0o755)
