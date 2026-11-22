"""Place an existing exported symbol on the shared path-index byte of this GNU DSO."""
from pathlib import Path
import struct,sys
def build(src:bytes,delta=0):
  data=bytearray(src)
  u=lambda f,p:struct.unpack_from('<'+f,data,p)
  sections=[u('IIQQQQIIQQ',u('Q',40)[0]+j*64) for j in range(u('H',60)[0])]
  dynamic=next((n,h) for n,h in enumerate(sections) if h[1]==6)
  n,d=dynamic
  i=next(i for i in range(0,d[5],16) if u('Q',d[4]+i)[0]==29)
  sym=next(s for s in sections if s[1]==11)
  entry=sym[4]+2*sym[9]
  assert data[entry+4]==0x12
  # Preserve the symbol's genuine exported "value" name and hash.
  data[entry+4]=0x11
  struct.pack_into('<HQQ',data,entry+6,n,d[3]+i+8+delta,1)
  return data
if __name__=='__main__':Path(sys.argv[2]).write_bytes(build(Path(sys.argv[1]).read_bytes(),int(sys.argv[3])))
