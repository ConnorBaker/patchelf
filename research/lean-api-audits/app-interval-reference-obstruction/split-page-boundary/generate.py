from pathlib import Path
import struct,hashlib,json
import argparse
a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);a=a.parse_args();D=Path(__file__).parent;inp=a.source;base=inp.read_bytes();key=b'wm71mgcaygrmf7nh2fhxysdr5d8nd0m3';ph=struct.unpack_from('<Q',base,32)[0];ps,n=struct.unpack_from('<HH',base,54);assert(ps,n)==(56,10)
old=131072;record=base[old:old+104];assert record.find(key)==49
first=0x60000;boundary=0x4000000;va=boundary-65536;noteFile=first+65536-65;noteVA=boundary-65;length=65536+39;gap=0x90000
b=bytearray(base);b.extend(bytes(gap+39-len(b)));b[131121:131153]=bytes(32);b[noteFile:noteFile+104]=record
# Put a complete expanded PHT in original free padding, retaining all source LOADs.
newph=4096;b[newph:newph+n*ps]=base[ph:ph+n*ps];ph=newph
struct.pack_into('<Q',b,32,ph);struct.pack_into('<H',b,56,n+2)
def row(x,i,vals):struct.pack_into('<IIQQQQQQ',x,ph+i*ps,*vals)
row(b,0,(1,5,0,0,0,ph+(n+2)*ps,ph+(n+2)*ps,65536));row(b,10,(1,4,first,va,va,length,length,65536));row(b,7,(4,4,noteFile,noteVA,noteVA,104,104,4));row(b,11,(0,0,0,0,0,0,0,0))
sh=struct.unpack_from('<Q',b,40)[0];ss,sn=struct.unpack_from('<HH',b,58)
for i in range(sn):
 at=sh+i*ss;typ=struct.unpack_from('<I',b,at+4)[0];off,size=struct.unpack_from('<QQ',b,at+24)
 if typ==7 and off==old and size==104:
  struct.pack_into('<Q',b,at+16,noteVA);struct.pack_into('<Q',b,at+24,noteFile)
(D/'source.so').write_bytes(b)
t=bytearray(b);row(t,10,(1,4,first,va,va,65536,65536,65536));row(t,11,(1,4,gap,boundary,boundary,39,39,65536));t[gap:gap+39]=b[first+65536:first+65536+39];t[first+65536:first+65536+39]=bytes(39);(D/'target.so').write_bytes(t)
assert b.count(key)==1 and t.count(key)==0
(D/'generation.json').write_text(json.dumps({'inputSha':hashlib.sha256(base).hexdigest(),'sourceSha':hashlib.sha256(b).hexdigest(),'targetSha':hashlib.sha256(t).hexdigest(),'key':key.decode(),'q':[boundary-16,16],'q2':[boundary,16],'sourcePhysical':[first+65536-16,first+65536],'targetPhysical':[first+65536-16,gap],'allWorlds':[4096,8192,16384,32768,65536]},indent=2))
