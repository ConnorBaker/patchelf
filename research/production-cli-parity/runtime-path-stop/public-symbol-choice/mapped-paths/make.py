from pathlib import Path
import struct,sys
src,out=map(Path,sys.argv[1:]);orig=src.read_bytes()
off0=0xf000;off1=0x11000
def without(buf,off):
 rows=[buf[i:i+16] for i in range(off,off+208,16)]
 filtered=[r for r in rows if int.from_bytes(r[:8],"little") not in (15,29)]
 buf[off:off+16*len(filtered)]=b"".join(filtered)
for physical,mapped in [(True,True),(False,True),(True,False),(False,False)]:
 b=bytearray(orig);b.extend(bytes(off1+4096-len(b)));b[off1:off1+4096]=b[off0:off0+4096]
 if not physical:without(b,0xff10)
 if not mapped:without(b,off1+0xf10)
 ph=int.from_bytes(b[32:40],"little")
 struct.pack_into("<IIQQQQQQ",b,ph+3*56,1,6,off1+0xff0,0x1fff0,0x1fff0,1,1,4096)
 (out/f"p{int(physical)}m{int(mapped)}.so").write_bytes(b)
