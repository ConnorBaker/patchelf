import sys,struct
from pathlib import Path
p=Path(sys.argv[1]); base=(p/'control.so').read_bytes()
for file,value in [('flags-control.so',0),('flags-counter.so',1)]:
 a=bytearray(base)
 for add,v in [(0,0),(65536,value)]: struct.pack_into('<QQ',a,0xff10+7*16+add,0x6ffffffb,v)
 (p/file).write_bytes(a)
