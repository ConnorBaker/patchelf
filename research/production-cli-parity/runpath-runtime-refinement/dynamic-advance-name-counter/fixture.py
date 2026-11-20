from pathlib import Path
import struct,sys
b=bytearray(Path(sys.argv[1]).read_bytes()); kind=sys.argv[2];get=lambda f,i:struct.unpack_from('<'+f,b,i)[0]
ph0=get('Q',32);sh0=get('Q',40);ph=next(i for i in range(ph0,ph0+get('H',56)*56,56) if get('I',i)==2);sh=next(i for i in range(sh0,sh0+get('H',60)*64,64) if get('I',i+4)==6)
off=get('Q',sh+24);va=get('Q',sh+16);rows=[];i=off
while get('Q',i):rows.append((i,get('Q',i),get('Q',i+8)));i+=16
length=i+16-off
for at in [ph+32,ph+40,sh+32]:struct.pack_into('<Q',b,at,length)
if kind=='alias':
    pos=next(p for p,t,v in rows if t==6)
    struct.pack_into('<Q',b,pos+8,va-8)
Path(sys.argv[3]).write_bytes(b)
print('declared bytes',length,'bounds',ph+32,ph+40,sh+32,'old rows',[(t,v) for _,t,v in rows])
