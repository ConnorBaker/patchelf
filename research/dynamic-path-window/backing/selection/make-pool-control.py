"""Bounded ELF64-LE fixture: extend dynstr backwards, preserve referenced texts.
Usage: python3 make-pool-control.py SOURCE OUTPUT [--shift {-2,0,1}] [--needed-at-one]
The input is the captured three-labels fixture, not an arbitrary ELF transformer.
"""
import argparse,hashlib,json,struct
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('source',type=Path);p.add_argument('output',type=Path)
p.add_argument('--shift',type=int,choices=[-2,0,1],default=0);p.add_argument('--row',type=int,choices=[1,2],default=1)
p.add_argument('--needed-at-one', action='store_true', help='Point DT_NEEDED at byte one of the extended string table')
args=p.parse_args()
a=bytearray(args.source.read_bytes());assert a[:6]==b'\x7fELF\x02\x01'
assert hashlib.sha256(a).hexdigest()=='2c292df6895e183723625e3d5622e5aab34df0a57d94269330a7c4ff087e655b'
ph,sh=struct.unpack_from('<QQ',a,32);pw,pn,sw,sn=struct.unpack_from('<4H',a,54)
assert (pw,sw)==(56,64)
programs=[struct.unpack_from('<II6Q',a,ph+pw*i) for i in range(pn)]
sections=[struct.unpack_from('<II4QII2Q',a,sh+sw*i) for i in range(sn)]
assert sections[4][1]==3 and sections[17][1]==6
rw,=[r for r in programs if r[0]==1 and r[1]==6]
dyn,=[r for r in programs if r[0]==2]
old,size=sections[4][4:6];new=ph+pw*args.row+8+2+args.shift;delta=old-new
newsize=old+size-new
load,=[r for r in programs if r[0]==1 and r[2]<=new and new+newsize<=r[2]+r[5]]
newva=load[3]+new-load[2]
assert delta>0 and a[new]==0 and a[new+newsize-1]==0
for at in range(dyn[2],dyn[2]+dyn[5],16):
    tag,value=struct.unpack_from('<QQ',a,at)
    if tag == 1 and args.needed_at_one:struct.pack_into('<Q',a,at+8,1)
    elif tag in [1,14,15,29]:struct.pack_into('<Q',a,at+8,value+delta)
    elif tag==5:struct.pack_into('<Q',a,at+8,newva)
    elif tag==10:struct.pack_into('<Q',a,at+8,newsize)
for off,val in [(16,newva),(24,new),(32,newsize)]:struct.pack_into('<Q',a,sh+4*sw+off,val)
for row in sections:
    if row[1]==11 and row[6]==4:
        assert row[9]==24
        for at in range(row[4],row[4]+row[5],24):
            name=struct.unpack_from('<I',a,at)[0]
            if name:struct.pack_into('<I',a,at,name+delta)
    if row[1]==0x6ffffffe and row[6]==4:
        at=row[4];version,count,file,aux,nxt=struct.unpack_from('<HHIII',a,at)
        assert version==1 and count==1 and nxt==0
        struct.pack_into('<I',a,at+4,file+delta)
        name=struct.unpack_from('<I',a,at+aux+8)[0]
        struct.pack_into('<I',a,at+aux+8,name+delta)
args.output.write_bytes(a)
print(json.dumps(dict(source=str(args.source),source_sha256=hashlib.sha256(args.source.read_bytes()).hexdigest(),output=str(args.output),output_sha256=hashlib.sha256(a).hexdigest(),pool_offset=new,pool_size=newsize,pool_address=newva,positive_index_shift=delta,first_byte=a[new],last_byte=a[new+newsize-1],shift=args.shift),indent=2))
