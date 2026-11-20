from pathlib import Path
from struct import unpack_from,pack_into
import sys
b=bytearray(Path(sys.argv[1]).read_bytes())
sh=unpack_from('<Q',b,40)[0]
i=8
rec=sh+i*64
assert unpack_from('<Q',b,rec+32)[0]==24
pack_into('<I',b,rec+4,11)
pack_into('<I',b,rec+40,9)
pack_into('<I',b,rec+44,1)
pack_into('<Q',b,rec+56,24)
out=Path(sys.argv[2]);out.write_bytes(b);out.chmod(0o755)
