import hashlib,struct,json,subprocess,sys
from pathlib import Path
import argparse
parser=argparse.ArgumentParser()
for name in ['binary','cli','cli_request','lib','lib_request','output']: parser.add_argument(name,type=Path)
opt=parser.parse_args()
d=opt.output.resolve();d.mkdir(exist_ok=False,parents=True)
binary=opt.binary.resolve()
h=lambda b: hashlib.sha256(b).hexdigest()
def observe(b):
 assert b[:6]==b'\x7fELF\x02\x01'
 u=lambda fmt,i:struct.unpack_from('<'+fmt,b,i)
 ph,n,s=u('Q',32)[0],u('H',56)[0],u('H',54)[0]
 programs=[u('IIQQQQQQ',ph+i*s) for i in range(n)]
 def file(va):
  hits=[off+va-v for kind,_,off,v,_,size,_,_ in programs if kind==1 and v<=va<v+size]
  assert len(set(hits))==1;return hits[0]
 ds=[(v,z) for k,_,_,v,_,z,_,_ in programs if k==2];assert len(ds)==1
 rows=[]; pos,sz=ds[0]
 for i in range(sz//16):
  tag,val=u('QQ',file(pos+16*i))
  if not tag:break
  rows.append((tag,val))
 q=dict(rows); assert q[11]==24
 counts={}
 if 4 in q:counts['sysv']=u('II',file(q[4]))[1]
 if 0x6ffffef5 in q:
  a=file(q[0x6ffffef5]);n,base,nbloom,_=u('IIII',a)
  first=a+16+8*nbloom
  bucket=u('I'*n,first); chain=first+n*4; m=base-1
  for start in bucket:
   if not start:continue
   idx=start
   while not (u('I',chain+4*(idx-base))[0]&1):idx+=1
   m=max(m,idx)
  counts['gnu']=m+1
 assert counts
 sample={}
 for k,count in counts.items():
  f=hashlib.sha256();noName=namedEmpty=0
  for idx in range(count):
   name=u('I',file(q[6]+24*idx))[0]
   assert name<q[10]
   z=b.index(0,file(q[5]+name),file(q[5])+q[10]);txt=b[file(q[5]+name):z]
   f.update(struct.pack('<BI',int(name!=0),len(txt))+txt)
   noName+=name==0;namedEmpty+=name!=0 and not txt
  sample[k]=[count,f.hexdigest(),noName,namedEmpty]
 return {'symtab':q[6],'syment':q[11],'hashes':{hex(k):q[k] for k in [4,0x6ffffef5] if k in q},'observed':sample}
cf={'cli':'e7ebbbc0c46167f1c5ad1ae04d55eb006973c1b941ee9fbceeab94d2b2438293','lib':'c19fc4a5ed487939b88b968794f7cf3121106b0484eddba1aeb53e487c8e5df3'}
r={'binary':h(binary.read_bytes()),'scope':'Actual f8 native process and nominal PT_LOAD file-backed ELF64LE read of dynamic symbol names. This probe does not execute the RuntimePair source qualifier or establish all page-world mappings.','cases':{}}
for k,expected in cf.items():
 src=getattr(opt,k).resolve()
 req=getattr(opt,k+'_request').resolve();out=d/(k+'-native')
 args=['--force-rpath','--set-rpath','@'+str(req),'--output',str(out),str(src)]
 run=subprocess.run([binary,*args],capture_output=True,check=True)
 a=src.read_bytes();b=out.read_bytes()
 x=observe(a);y=observe(b); assert h(b)==expected and x==y
 r['cases'][k]={'source':h(a),'request':h(req.read_bytes()),'output':h(b),'size':len(b),'symbolInputsAndObservedNames':x,'sourceAndTargetMatch':x==y}
 out.unlink()
(d/'native-symbol.json').write_text(json.dumps(r,indent=2)+'\n')
