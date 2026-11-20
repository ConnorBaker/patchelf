import hashlib,json,struct,subprocess,sys
from pathlib import Path
base,prior,joint,cpp,out=map(lambda s:Path(s).resolve(),sys.argv[1:])
out.mkdir()
for name in ('new','old'): (out/name).symlink_to(base/name,target_is_directory=True)
digest=lambda b:hashlib.sha256(b).hexdigest()
def word(b,o,fmt='<Q'):return struct.unpack_from(fmt,b,o)[0]
def image(b):
 ph=word(b,32)
 programs=[struct.unpack_from('<IIQQQQQQ',b,ph+56*i) for i in range(word(b,56,'<H'))]
 return programs
def offset(b,va):
 return next(off+va-v for t,_,off,v,_,fs,_,_ in image(b) if t==1 and v<=va<v+fs)
def roots(b):
 d=next(p for p in image(b) if p[0]==2)
 rows={}
 for i in range(d[5]//16):
  off=d[2]+16*i;tag,val=struct.unpack_from('<QQ',b,off)
  if not tag:break
  rows[tag]=(off,d[3]+16*i,val)
 return rows
def guest(p):
 x=subprocess.run([sys.executable,'-c','import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).answer())',p],capture_output=True,text=True)
 return [x.returncode,x.stdout.strip(),x.stderr]
def inspect(p):
 b=p.read_bytes();rs=roots(b)
 return dict(sha=digest(b),apiVersion=word(b,offset(b,rs[0x6ffffff0][2]+4),'<H'),guest=guest(p))
def run(editor,src,dst,force=False):
 marker=b'unchanged destination';dst.write_bytes(marker)
 p=subprocess.run([editor,*(['--force-rpath'] if force else []),'--set-rpath','$ORIGIN/new','--output',dst,src],capture_output=True,text=True)
 return dict(status=p.returncode,stderr=p.stderr,unchanged=dst.read_bytes()==marker,output=inspect(dst) if p.returncode==0 else None)
b=bytearray((base/'source.so').read_bytes());rs=roots(b);vt=rs[0x6ffffff0];vpos=offset(b,vt[2])
for i,k in enumerate([15,4]):struct.pack_into('<H',b,offset(b,rs[0x6ffffffe][2])+16+16*i+6,k)
alias=rs[15][1]-4
# Set the independently declared version table to the exact original loaded halfwords in both controls.
b[vpos:vpos+10]=b[offset(b,alias):offset(b,alias)+10]
res={}
for name,where in [('disjoint',vt[2]),('overlap',alias)]:
 struct.pack_into('<Q',b,vt[0]+8,where)
 src=out/(name+'.so');src.write_bytes(b); entry=res[name]={'source':inspect(src),'edits':{}}
 assert entry['source']['guest']==[0,'35','']
 for label,editor in [('cpp',cpp),('prior',prior),('joint',joint)]:
  for force in (False,True):
   entry['edits'][label+str(force)]=run(editor,src,out/(name+label+str(force)+'.so'),force)
 assert src.read_bytes()==b
# Independent constructive repair of the prior output: elect the already equal nominal table.
fixed=bytearray((out/'overlappriorFalse.so').read_bytes())
struct.pack_into('<Q',fixed,roots(fixed)[0x6ffffff0][0]+8,vt[2]); repaired=out/'fixed.so';repaired.write_bytes(fixed)
res['repair']=inspect(repaired);res['repeat']=run(joint,repaired,out/'repeat.so')
assert res['overlap']['edits']['priorFalse']['output']['guest'][1]=='88'
assert res['overlap']['edits']['jointFalse']['unchanged'] and res['repair']['guest'][1]=='35'
assert res['disjoint']['edits']['jointFalse']['output']['guest'][1]=='35'
(out/'results.json').write_text(json.dumps(res,indent=2)+'\n')
