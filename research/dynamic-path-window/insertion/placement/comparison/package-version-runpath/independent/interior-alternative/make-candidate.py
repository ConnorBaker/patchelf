"""Finite same-pool placement discriminator on the pinned live GNU alias."""
import argparse,hashlib,json,struct
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--input',type=Path,required=True);p.add_argument('--output',type=Path,required=True)
a=p.parse_args();src=a.input.resolve();dst=a.output.resolve()
assert src!=dst and not dst.exists(), "use a fresh physically distinct output"
wire=src.read_bytes();expected='ca9b2074f072bb9e2bbeef6077e4a880c213b0fa4e1a16bcfaae943d1f420a53'
assert hashlib.sha256(wire).hexdigest()==expected
b=bytearray(wire);u=lambda fmt,at:struct.unpack_from('<'+fmt,b,at)
assert b[:6]==b'\x7fELF\x02\x01'
phoff=u('Q',32)[0];entsize,count=u('HH',54)
rows=[u('IIQQQQQQ',phoff+i*entsize) for i in range(count)]
selected=[r for r in rows if r[0]==2];assert len(selected)==1
dynamic=selected[0];tags={};n=0
while True:
    tag,value=u('QQ',dynamic[2]+16*n)
    if tag==0:break
    if tag in (5,10):assert tag not in tags
    tags[tag]=value;n+=1
maps=[r[2]+tags[5]-r[3] for r in rows if r[0]==1 and r[3]<=tags[5] and tags[5]+tags[10]<=r[3]+r[5]]
assert len(maps)==1
base=maps[0];size=tags[10];index=1660;text=b'$ORIGIN/lib\0'
assert (base,size)==(2016,1703) and index+len(text)<=size
assert wire[base+index-1:base+index+len(text)]==b'\0'*(len(text)+1)
assert wire[base+1681:base+1692]==b'GLIBC_2.34\0'
assert wire.find(text,base,base+size)==-1
b[base+index:base+index+len(text)]=text
struct.pack_into('<QQ',b,dynamic[2]+16*n,29,index)
assert len(b)==len(wire) and b[base+1681:base+1692]==b'GLIBC_2.34\0'
dst.write_bytes(b)
assert src.read_bytes()==wire
print(json.dumps({'source_sha256':expected,'target_sha256':hashlib.sha256(b).hexdigest(),'pool_offset':base,'pool_size':size,'chosen_index':index,'dynamic_slot':dynamic[2]+16*n,'same_size':True,'request':'$ORIGIN/lib'},indent=2))
