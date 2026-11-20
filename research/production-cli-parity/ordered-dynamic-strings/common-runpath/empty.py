import sys,struct
from pathlib import Path
src,output=map(Path,sys.argv[1:]); b=bytearray(src.read_bytes()); un=lambda fmt,p:struct.unpack_from("<"+fmt,b,p)
sh,=un("Q",40); st,n=un("HH",58); secs=[un("IIQQQQIIQQ",sh+i*st) for i in range(n)]
sym,=[r for r in secs if r[1]==11]; pool=secs[sym[6]]
idx=next(i for i in range(1,pool[5]) if b[pool[4]+i]==0)
assert un("I",sym[4]+24)==(0,)
struct.pack_into("<I",b,sym[4]+24,idx); output.write_bytes(b)
