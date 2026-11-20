"""Create matched root/record controls without altering the linked version section."""
from hashlib import sha256
from pathlib import Path
import struct
import sys
data = bytearray(Path(sys.argv[1]).read_bytes())
assert sha256(data).hexdigest() == "a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88"
out = Path(sys.argv[2])
read = lambda fmt, p: struct.unpack_from("<"+fmt,data,p)
ph, sh = read("QQ",32)
pe,pn,se,sn = read("HHHH",54)
programs = [read("IIQQQQQQ",ph+i*pe) for i in range(pn)]
sections = [read("IIQQQQIIQQ",sh+i*se) for i in range(sn)]
need, = [s for s in sections if s[1]==0x6ffffffe]
dyn, = [p for p in programs if p[0]==2]
i, = [i for i,p in enumerate(programs) if p[:2]==(1,5) and p[5]==p[6]]
rx=programs[i]
start=(rx[2]+rx[5]+7)//8*8
end=start+need[5]
assert end<=len(data) and not any(data[start:end])
assert all(s[1]==8 or not s[5] or s[4]>=end or s[4]+s[5]<=start for s in sections)
assert all(k==i or p[2]>=end or p[2]+p[5]<=start for k,p in enumerate(programs))
data[start:end]=data[need[4]:need[4]+need[5]]
struct.pack_into("<QQ",data,ph+i*pe+32,end-rx[2],end-rx[2])
ptr, = [p+8 for p in range(dyn[2],dyn[2]+dyn[5],16) if read("Q",p)[0]==0x6ffffffe]
assert read("Q",ptr)[0]==need[3]
newbase=rx[3]+start-rx[2]
(out/"source").write_bytes(data)
struct.pack_into("<Q",data,ptr,newbase)
(out/"moved").write_bytes(data)
oldindex=read("I",start+4)[0]
pool=sections[need[6]]
assert data[pool[4]+oldindex]!=0
struct.pack_into("<I",data,start+4,oldindex+1)
(out/"different").write_bytes(data)
(out/"args").write_text(f"{ptr} {newbase} {start+4} {oldindex+1}\n")
