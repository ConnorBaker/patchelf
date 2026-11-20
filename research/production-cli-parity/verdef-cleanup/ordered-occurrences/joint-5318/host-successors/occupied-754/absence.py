from pathlib import Path
import struct,sys
orig,out=map(Path,sys.argv[1:]);out.mkdir(parents=True,exist_ok=False)
b=orig.read_bytes();u=struct.unpack_from
assert b[:6]==b'\x7fELF\x02\x01'
ph=u('<Q',b,32)[0];stride,n=u('<HH',b,54);dp,=[ph+i*stride for i in range(n) if u('<I',b,ph+i*stride)[0]==2]
_,_,o,va,_,l,_,_=u('<IIQQQQQQ',b,dp)
ents={}
for i in range(o,o+l,16):
 k,v=u('<QQ',b,i)
 if k==0:break
 ents[k]=(i,v)
def edit(name,changes):
 data=bytearray(b)
 for idx,fmt,val in changes:struct.pack_into(fmt,data,idx,val)
 (out/name).write_bytes(data)
def val(k,x):return (ents[k][0]+8,'<Q',x)
def tag(k,x):return (ents[k][0],'<Q',x)
edit('absent-both',[tag(7,0x70001001),tag(23,0x70001002)])
edit('empty-plt',[val(2,0),val(23,2**64-1)])
edit('unaligned-plt',[val(23,ents[23][1]+1),val(2,24)])
edit('no-pt-dynamic',[(dp,'<I',0)])
edit('zero-dynamic-extent',[(dp+32,'<Q',0)])
edit('dangling-plt',[tag(2,0x70001002)])
stop=i+16-o
for name,limit in [('complete-terminator',stop),('partial-terminator',stop-1),('partial-padding',stop+1),('split-padding',0x440)]:
 edit(name,[(dp+32,'<Q',limit),(dp+40,'<Q',limit)])
# Each chosen table contains the same complete 24 bytes; addresses differ.
base=ents[23][1];loads=[u('<IIQQQQQQ',b,ph+j*stride) for j in range(n) if u('<I',b,ph+j*stride)[0]==1]
ld,=[x for x in loads if x[3]<=base and base+24<=x[3]+x[5]]
pos=ld[2]+base-ld[3];original=b[pos:pos+24];alt=pos+49
assert base%8==0 and alt+24<ld[2]+ld[5]
for name,addr in [('aligned-clone',base),('unaligned-identical',base+49)]:
 data=bytearray(b);data[alt:alt+24]=original
 for idx,fmt,x in [val(23,addr),val(2,24)]:struct.pack_into(fmt,data,idx,x)
 (out/name).write_bytes(data)
