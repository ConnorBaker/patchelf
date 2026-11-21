"""Check the actual ordinary written files and reopen through both ELF32 table origins."""
from pathlib import Path
import shutil,json,struct,subprocess,tempfile,sys,os,hashlib
d=Path(sys.argv[1]);p=d/'split';expect=json.loads((p/'candidate-results.json').read_bytes())
sha=lambda b:hashlib.sha256(b).hexdigest()
def rows(b,pos,length):
 a=[]
 for off in range(pos,pos+length,8):
  k,n=struct.unpack_from('<II',b,off)
  if k==0:return a
  a.append([off,k,n])
 raise ValueError('missing terminator')
def read(b):
 ph=struct.unpack_from('<I',b,28)[0];sh=struct.unpack_from('<I',b,32)[0];ps=[struct.unpack_from('<8I',b,ph+i*32) for i in range(struct.unpack_from('<H',b,44)[0])];ss=[struct.unpack_from('<10I',b,sh+i*40) for i in range(struct.unpack_from('<H',b,48)[0])]
 mapva=lambda v:next(s[1]+v-s[2] for s in ps if s[0]==1 and s[2]<=v<s[2]+s[4])
 s=next(x for x in ss if x[1]==6);h=next(x for x in ps if x[0]==2);linked=rows(b,s[4],s[5]);loaded=rows(b,mapva(h[2]),h[4]);rv=next((v for c,k,v in loaded if k==5),None)
 return {label:[[off,k,n,(b[pool+n:b.index(0,pool+n)].decode(errors="replace") if pool is not None else None)] for off,k,n in active if k in [15,29]] for label,active,pool in [('section',linked,ss[s[6]][4]),('runtime',loaded,(mapva(rv) if rv is not None else None))]}
q=d/'guest/usr/bin/qemu-mipsel-static';root=d/'guest/cross-mips/prefix/usr/mipsel-linux-gnu'
def call(args):
 r=subprocess.run(args,capture_output=True,env={k:v for k,v in os.environ.items() if k not in ['LD_LIBRARY_PATH','LD_PRELOAD','QEMU_SET_ENV']});return [r.returncode,r.stdout.decode(errors='replace'),r.stderr.decode(errors='replace')]
def guests(path):
 with tempfile.TemporaryDirectory() as t:
  top=Path(t);pkg=top/'original';pkg.mkdir();shutil.copytree(p/'libs',pkg/'libs');shutil.copyfile(path,pkg/'main');(pkg/'main').chmod(0o755)
  before=call([q,'-L',root,pkg/'main']);m=top/'moved';pkg.rename(m);after=call([q,'-L',root,m/'main']);(m/'libs/libbar.so').unlink();absent=call([q,'-L',root,m/'main'])
  return dict(sourceTree=before,movedTree=after,withoutBar=absent)
result={}
for name,expected in expect.items():
 f=p/name;src=f.read_bytes();force=name.startswith('15-');opt=['--force-rpath'] if force else []
 req='@'+str(p/'tail-request') if name.endswith('tail-src') else '$ORIGIN/libs'
 entry=result[name]=dict(source=sha(src),original=read(src),sourceGuest=guests(f))
 for role,editor in [('editor','previous'),('proposed','candidate'),('upstream','reference')]:
  out=p/'out';out.write_bytes(b'preexisting');out.chmod(0o640)
  proc=call([d/editor,*opt,'--set-rpath',req,'--output',out,f]);b=out.read_bytes()
  item=entry[editor]=dict(process=proc,sha=sha(b),mode=oct(out.stat().st_mode&511),unchangedSentinel=b==b'preexisting')
  if not proc[0]:
   item.update(changed=[i for i,(x,y) in enumerate(zip(src,b)) if x!=y] if len(src)==len(b) else None,result=read(b),guest=guests(out))
   again=p/'again';repeat=call([d/editor,*opt,'--set-rpath',req,'--output',again,out]);item['repeat']=[repeat[0],again.exists() and b==again.read_bytes()];again.unlink(missing_ok=True)
  if role!='upstream':
   assert proc[0]==expected[role]['rc'],(name,role,item)
   if proc[0]:assert item['unchangedSentinel'] and item['mode']=='0o640' and proc[2].strip()==expected[role]['error']
   else:assert item['sha']==expected[role]['sha'] and item['changed']==expected[role]['changed'] and item['repeat']==[0,True]
(d/'new-split.json').write_text(json.dumps(result,indent=2)+'\n')
