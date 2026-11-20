import struct,sys
from pathlib import Path
source,folder=map(Path,sys.argv[1:]); folder.mkdir(exist_ok=True)
def make(n):
 b=bytearray(source.read_bytes())
 def rd(fmt,o):return struct.unpack_from('<'+fmt,b,o)
 def put(fmt,o,*d):struct.pack_into('<'+fmt,b,o,*d)
 h=rd('16sHHIQQQIHHHHHH',0)
 ph=[(h[5]+i*h[9],rd('II6Q',h[5]+i*h[9])) for i in range(h[10])]
 sh=[(h[6]+i*h[11],rd('II4QII2Q',h[6]+i*h[11])) for i in range(h[12])]
 dyn=next(x for _,x in ph if x[0]==2);rows={}
 for i in range(dyn[2],dyn[2]+dyn[5],16):
  tag,value=rd('QQ',i)
  if not tag:break
  rows[tag]=(i+8,value)
 ps,pool=next((p,x) for p,x in sh if x[1]==3 and x[3]==rows[5][1])
 vs,ver=next((p,x) for p,x in sh if x[1]==0x6ffffffe)
 pos,size=pool[4:6]
 first=next(p for p,q in ph if q[0]==1 and q[2]==0)
 b[pos+size:pos+size+n+1]=b'a'*n+b'\0'
 put('Q',ps+32,size+n+1);put('Q',rows[10][0],size+n+1);put('QQ',first+32,pos+size+n+1,pos+size+n+1)
 old=ver[4]; _,_,provider,aux,_=rd('HHIII',old)
 start=0x40000;length=16+16*n
 b.extend(bytes(start+length-len(b)))
 put('HHIII',start,1,n,provider,16,0)
 for i in range(n):
  # Each distinct suffix occupies a subset of the same one physical string.
  put('IHHII',start+16+i*16,0,0,i+2,size+i,0 if i+1==n else 16)
 put('Q',rows[0x6ffffffe][0],start);put('QQQ',vs+16,start,start,length)
 spare=next(p for p,q in ph if q[0]==0x6474e551)
 put('II6Q',spare,1,4,start,start,start,length,length,0x10000)
 (folder/f'n{n}.so').write_bytes(b)
for n in [126,127,128,129]:make(n)
