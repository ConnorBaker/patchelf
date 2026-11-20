from pathlib import Path
import sys,struct,hashlib,subprocess,json
source,work,candidate,upstream=map(Path,sys.argv[1:])
work.mkdir()
def run(args):
 p=subprocess.run(args,capture_output=True,text=True)
 return {'status':p.returncode,'out':p.stdout.strip(),'err':p.stderr.strip()}
def lookup(p):
 return run([sys.executable,'-c',"""import ctypes, sys
x=ctypes.CDLL(sys.argv[1])
try: print(x.never_exported)
except AttributeError: print("missing")""",p])
def loadOffset(b,va):
 off=struct.unpack_from('<Q',b,32)[0]
 for j in range(struct.unpack_from('<H',b,56)[0]):
  kind,flags,pos,addr,_,sz,mem,alig=struct.unpack_from('<II6Q',b,off+56*j)
  if kind==1 and addr<=va<addr+sz:return pos+(va-addr)
 raise ValueError(va)
def tags(b):
 off=struct.unpack_from('<Q',b,32)[0]
 p=next(struct.unpack_from('<Q',b,off+56*i+8)[0] for i in range(struct.unpack_from('<H',b,56)[0]) if struct.unpack_from('<I',b,off+56*i)[0]==2)
 ret={}
 while (tag:=struct.unpack_from('<Q',b,p)[0]):
  ret[tag]=struct.unpack_from('<Q',b,p+8)[0];p+=16
 return ret
results={}
for style,tag,word,val,name in [('sysv',4,3,1,'sysv-dead-chain'),('both',4,3,1,'both-dead-chain'),('gnu',0x6ffffef5,2,3,'gnu-bloom-three'),('both',0x6ffffef5,2,3,'both-bloom-three'),('gnu',0x6ffffef5,1,0,'gnu-offset-zero'),('gnu',0x6ffffef5,1,2,'gnu-offset-two')]:
 pristine=(source/(style+'-mixed')).read_bytes()
 b=bytearray(pristine); pos=loadOffset(b,tags(b)[tag])+word*4
 struct.pack_into('<I',b,pos,val)
 src=work/name; src.write_bytes(b)
 res={'input':hashlib.sha256(b).hexdigest(),'before':lookup(src),'changedOffset':pos,'old':struct.unpack_from('<I',pristine,pos)[0],'new':val}
 for k,exe in [('candidate',candidate),('upstream',upstream)]:
  out=work/(name+'-'+k);out.write_bytes(b'SENTINEL')
  e=run([exe,'--set-rpath','$ORIGIN/pkg','--output',out,src]); res[k]=e
  if e['status']==0:res[k+'-lookup']=lookup(out);res[k+'-bytes']=hashlib.sha256(out.read_bytes()).hexdigest()
  else:assert out.read_bytes()==b'SENTINEL'
 results[name]=res
(work/'results.json').write_text(json.dumps(results,indent=2)+'\n')
for k,r in results.items():print(k,r['before'],r['candidate'],r.get('candidate-lookup'),r['upstream'],r.get('upstream-lookup'))
