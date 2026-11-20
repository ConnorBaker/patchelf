"""Bounded independent class/endian two-root observations."""
import struct,hashlib
def read(data):
 wide=data[4]==2;end='<' if data[5]==1 else '>';w='Q' if wide else 'I'
 get=lambda fmt,pos:struct.unpack_from(end+fmt,data,pos)
 ph,sh=get(w*2,32 if wide else 28);ps,pn,ss,sn=get('HHHH',54 if wide else 42)
 sections=[get('IIQQQQIIQQ' if wide else 'IIIIIIIIII',sh+i*ss) for i in range(sn)]
 programs=[get('IIQQQQQQ' if wide else 'IIIIIIII',ph+i*ps) for i in range(pn)]
 programs=[(r[0],r[2],r[3],r[5]) if wide else (r[0],r[1],r[2],r[4]) for r in programs]
 def rows(pos,n):
  out=[]
  for tag,value in struct.iter_unpack(end+w*2,data[pos:pos+n]):
   if tag==0:return out
   out.append((tag,value))
  raise ValueError('no terminator')
 dyn,=[s for s in sections if s[1]==6];linked=sections[dyn[6]]
 _,pos,_,n=next(r for r in programs if r[0]==2);runtime=rows(pos,n)
 addr=dict(runtime)[5];length=dict(runtime)[10]
 pool,=[offset+addr-vaddr for tag,offset,vaddr,size in programs if tag==1 and vaddr<=addr and addr+length<=vaddr+size]
 def observe(rs,pool,length):
  strings=[]
  for tag,off in rs:
   if tag in (1,14,15,29):
    assert off<length;stop=data.index(0,pool+off,pool+length)
    strings.append([tag,data[pool+off:stop].hex()])
  gnu=[]
  for tag,addr in rs:
   if tag==0x6ffffef5:
    owner,=[s for s in sections if s[1]==0x6ffffff6 and s[3]==addr]
    loc,=[off+addr-va for kind,off,va,n in programs if kind==1 and va<=addr and addr+owner[5]<=va+n]
    gnu.append(hashlib.sha256(data[loc:loc+owner[5]]).hexdigest())
  return {'gnu_hash':gnu,'strings':strings,'flags1':next((v for k,v in rs if k==0x6ffffffb),0),
    'other_rows':[[k,v] for k,v in rs if k not in (1,14,15,29,5,10,0x6ffffffb,0x6ffffef5)]}
 return {'section':observe(rows(dyn[4],dyn[5]),linked[4],linked[5]),'runtime':observe(runtime,pool,length)}
