"""Run a recovered source through the real command, then reopen providers and opaque bytes."""
from pathlib import Path
import hashlib,struct,json,subprocess,sys,os
from roles import observe
from recovery import version_views
cli,original,roles,workspace,provider=Path(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]),Path(sys.argv[4]),Path(sys.argv[5])
workspace.mkdir(exist_ok=False)
results={}
def call(args,**kw):
 r=subprocess.run(args,capture_output=True,timeout=60,**kw)
 return r.returncode,r.stdout.decode(errors='replace').strip(),r.stderr.decode(errors='replace')
def digest(b):return hashlib.sha256(b).hexdigest()
def payload(b):
 po=struct.unpack_from('<Q',b,32)[0];stride,n=struct.unpack_from('<HH',b,54);selected=[]
 for i in range(n):
  p=po+i*stride;kind=struct.unpack_from('<I',b,p)[0]
  if kind==0x6ffea000:
   off=struct.unpack_from('<Q',b,p+8)[0];sz=struct.unpack_from('<Q',b,p+32)[0];assert off+sz<=len(b)
   selected.append([kind,off,sz,b[off:off+sz].hex()])
 return selected
def meanings(rows):return [(kind,raw) for kind,off,sz,raw in rows]
for f in (original,roles/'covered',roles/'adjacent'):
 old=f.read_bytes();j=results[f.name]={'src':digest(old),'srcPayload':payload(old)};d=workspace/f.name;d.mkdir();inp=f
 for n,args in [('set',['--set-rpath','GLIBCXX_3.4.32']),('repeat',['--set-rpath','GLIBCXX_3.4.32']),('remove',['--remove-rpath']),('twice',['--remove-rpath'])]:
  dest=d/n;dest.write_bytes(b'sentinel');r=call([cli,*args,'--output',dest,inp]);out=dest.read_bytes();v=j[n]={'rc':r[0],'err':r[2].strip(),'dest':digest(out)}
  if r[0]:assert out==b'sentinel';break
  dest.chmod(0o755);env={**os.environ,'LD_DEBUG':'libs'};env.pop('LD_LIBRARY_PATH',None);env.pop('LD_PRELOAD',None)
  native=call([dest,'--version'],env=env,cwd=provider.parent.parent);v.update({'print':call([cli,'--print-rpath',dest])[:2],'bytesEqualInput':out==inp.read_bytes(),'outputPayloads':payload(out),'unrelatedFilePayload':meanings(payload(out))==meanings(payload(old)),'bothVersionsUnchanged':version_views(out)==version_views(old),'unchangedSymbols':[x['symNames'] for x in observe(out)['program']]==[x['symNames'] for x in observe(old)['program']],'apt':[native[0],native[1],[l.split('calling init: ')[1] for l in native[2].splitlines() if 'calling init:' in l and 'libapt-private.so' in l]]});inp=dest
 assert f.read_bytes()==old
print(json.dumps(results,indent=2))
