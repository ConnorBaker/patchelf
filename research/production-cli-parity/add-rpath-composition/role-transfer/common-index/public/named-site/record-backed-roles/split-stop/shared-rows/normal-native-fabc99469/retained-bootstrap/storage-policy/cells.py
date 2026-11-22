from pathlib import Path
import struct,json
def roots(b):
 ph,h=struct.unpack_from('<QQ',b,32)
 ps,np,ss,ns,shstr=struct.unpack_from('<HHHHH',b,54)
 pp=[struct.unpack_from('<IIQQQQQQ',b,ph+i*ps) for i in range(np)]
 sh=[struct.unpack_from('<IIQQQQIIQQ',b,h+i*ss) for i in range(ns)]
 st=sh[shstr];ns=b[st[4]:st[4]+st[5]]
 named={ns[s[0]:].split(b'\0')[0]:s for s in sh}
 return pp,[named[n] for n in [b'.dynamic',b'.dynstr']]
def at(b,va,n):
 ph,_=roots(b)
 for r in reversed(ph):
  if r[0]==1 and r[3]<=va and va+n<=r[3]+r[5]:return b[r[2]+va-r[3]:r[2]+va-r[3]+n]
def cmp(src,res):
 a=src.read_bytes();b=res.read_bytes();_,s=roots(a)
 return [at(a,r[3],r[5])==at(b,r[3],r[5]) for r in s]
