import struct,sys
from pathlib import Path
p=Path(sys.argv[1]);b=bytearray(p.read_bytes());out=Path(sys.argv[2]);count=int(sys.argv[3]);mode=sys.argv[4]
get=lambda o:struct.unpack_from('<I',b,o)[0]
def w(o,x):struct.pack_into('<I',b,o,x)
def h(o,x):struct.pack_into('<H',b,o,x)
sho=get(32);sn=struct.unpack_from('<H',b,48)[0];sh={get(sho+j*40+4):sho+j*40 for j in range(sn)}
dyn=get(sh[6]+16);off=lambda kind:get(sh[kind]+16)
rows={get(dyn+j):dyn+j for j in range(0,get(sh[6]+20),8) if get(dyn+j)}
rx=rows[1];sx=rows[14];assert sx==rx+8
b[rx:rx+8],b[sx:sx+8]=b[sx:sx+8],b[rx:rx+8];rx=sx
pool=off(3) if 3 in sh else 0
st=next((sho+j*40 for j in range(sn) if get(sho+j*40+4)==3 and get(sho+j*40+12)==get(rows[5]+4)),None)
pool=get(st+16);raw=b[pool:pool+get(st+20)];old=raw.index(b'old.so\0');new=raw.index(b'V2\0');assert get(rx+4)==old
sym=off(11);n=get(sh[11]+20)//16
s=next(k for k in range(n) if raw[get(sym+16*k):].startswith(b'answer\0'));assert s>1
w(sh[11]+20,count*16);w(off(5)+4,count);w(sh[0x6fffffff]+20,count*2)
vd=off(0x6ffffffd)
while True:
 aux=vd+get(vd+12);name=raw[get(aux):].split(b'\0')[0]
 if name==b'V1':h(vd+4,old)
 if name==b'V2':h(vd+4,new)
 step=get(vd+16)
 if not step:break
 vd+=step
if mode=='alias':
 w(rows[0x6ffffff0]+4,rx+4-2*s)
elif mode=='safe':
 h(off(0x6fffffff)+2*s,old)
else:raise ValueError(mode)
out.write_bytes(b);print('ordinal',s,'count',count,'versions',old,new,'neededWord',rx+4,'versym',hex(get(rows[0x6ffffff0]+4)))
