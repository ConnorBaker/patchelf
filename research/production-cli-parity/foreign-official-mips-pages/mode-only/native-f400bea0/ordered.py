"""Read the ordered string roles at the section and LOAD-selected origins in the actual published file."""
from pathlib import Path
import sys,tempfile,struct,json,hashlib,subprocess,shutil,os
from independent import original
d=Path(sys.argv[1])
def read(b):
 ph=struct.unpack_from('<I',b,28)[0];sh=struct.unpack_from('<I',b,32)[0]
 ps=[struct.unpack_from('<8I',b,ph+i*32) for i in range(struct.unpack_from('<H',b,44)[0])];ss=[struct.unpack_from('<10I',b,sh+i*40) for i in range(struct.unpack_from('<H',b,48)[0])]
 def va(n):return next(s[1]+n-s[2] for s in ps if s[0]==1 and s[2]<=n<s[2]+s[4])
 def rows(p,l):
  rs=[]
  for off in range(p,p+l,8):
   tag,value=struct.unpack_from('<II',b,off)
   if not tag: return rs
   rs.append([tag,value])
  raise ValueError('unterminated DYNAMIC')
 s=next(x for x in ss if x[1]==6);h=next(x for x in ps if x[0]==2)
 sr=rows(s[4],s[5]);rr=rows(va(h[2]),h[4])
 def names(p,rs):
  return [[k,b[p+n:b.index(0,p+n)].decode()] for k,n in rs if k in [1,14,15,29,0x7fffffff,0x7ffffffd]]
 return {'linked':names(ss[s[6]][4],sr),'runtime':names(va(next(n for k,n in rr if k==5)),rr)}
def retag(roles,t):return {r:[[t if k in [15,29] else k,n] for k,n in rows] for r,rows in roles.items()}
def run(args):
 s=subprocess.run(args,env={k:v for k,v in os.environ.items() if k not in ['LD_LIBRARY_PATH','LD_PRELOAD','QEMU_SET_ENV']},capture_output=True)
 return [s.returncode,s.stdout.decode(errors='replace'),s.stderr.decode(errors='replace')]
q=d/'guest/usr/bin/qemu-mipsel-static';root=d/'guest/cross-mips/prefix/usr/mipsel-linux-gnu'
def live(binary,t):
 un=t/'installed';un.mkdir();shutil.copytree(d/'split/libs',un/'libs');(un/'main').write_bytes(binary);(un/'main').chmod(0o755)
 a=run([q,'-L',root,un/'main']);m=t/'moved';un.rename(m);b=run([q,'-L',root,m/'main'])
 specialized=(d/'fixtures/provider.elf.prepared').read_bytes().replace(b'/nonexistent\0',b'$ORIGIN'.ljust(13,b'\0'));(m/'libs/libfoo.so').write_bytes(specialized);c=run([q,'-L',root,m/'main'])
 (m/'libs/libbar.so').unlink();absent=run([q,'-L',root,m/'main']);shutil.rmtree(m)
 return [a,b,c,absent]
results={};base=(d/'fixtures/free.elf').read_bytes();hs=lambda b:hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
 t=Path(tmp)
 for kind in ['interleaved','different-name','bad-path','two-paths']:
  before,_,_=original(base,kind);assert before.count(b'/nonexistent\0')==1;before=before.replace(b'/nonexistent\0',b'$ORIGIN/libs\0');meaning=read(before)
  summary=results[kind]=dict(source=hs(before),roles=meaning,guest=live(before,t))
  for name in ['candidate','previous','reference']:
   events=[];summary[name]=events;src=t/'source';src.write_bytes(before)
   for tag in [15,29,29,15,15]:
    args=['--force-rpath'] if tag==15 else [];out=t/'out';out.write_bytes(b'sentinel');out.chmod(0o640)
    r=run([d/name,*args,'--set-rpath','$ORIGIN/libs','--output',out,src]);after=out.read_bytes()
    row=dict(tag=tag,proc=r,input=hs(src.read_bytes()),output=hs(after));events.append(row)
    if r[0]:row['untouched']=after==b'sentinel';assert row['untouched'];break
    try:row['roles']=read(after)
    except (StopIteration,ValueError,struct.error):row['roles']=None
    row['guest']=live(after,t)
    if name=='candidate':
     assert row['roles']==retag(meaning,tag)
     assert [g[0] for g in row['guest']]==[46 if tag==15 else 127,46 if tag==15 else 127,46,127]
    src.write_bytes(after)
   if name=='candidate' and kind in ['interleaved','different-name']:
    assert len(events)==5 and events[0]['output']==events[3]['output']==events[4]['output']==hs(before) and events[1]['output']==events[2]['output']
   if name=='candidate' and kind in ['bad-path','two-paths']:assert len(events)==1 and events[0]['proc'][0]==1
(d/'ordered.json').write_text(json.dumps(results,indent=2)+'\n')
