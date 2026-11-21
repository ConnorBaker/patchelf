"""Compare emitted bytes, both path readers, and the provider actually bound by glibc."""
from pathlib import Path
import hashlib,itertools,json,os,runpy,struct,subprocess,sys,tempfile
d,r=map(Path,sys.argv[1:]); h=lambda b:hashlib.sha256(b).hexdigest()
fixture=runpy.run_path(str(r/'research/production-cli-parity/dual-path-provider/replay.py'))
def paths(b):
 rows,base=fixture['dynamic'](b);out=[]
 for _,kind,off in rows:
  if not kind:break
  if kind in (15,29):out.append([kind,b[base+off:b.index(0,base+off)].hex()])
 return out
def mapped(b):
 ph=struct.unpack_from('<Q',b,32)[0];step,count=struct.unpack_from('<HH',b,54)
 seg=[struct.unpack_from('<IIQQQQQQ',b,ph+i*step) for i in range(count)]
 p,=[p for p in seg if p[0]==2]
 def physical(va):
  found={q[2]+va-q[3] for q in seg if q[0]==1 and q[3]<=va<q[3]+q[5]}
  assert len(found)==1
  return found.pop()
 rows=[]
 for i in range(p[5]//16):
  t,v=struct.unpack_from('<QQ',b,physical(p[3]+i*16))
  if t==0:break
  rows.append((t,v))
 pool=dict(rows)[5];out=[]
 for k,n in rows:
  if k in (15,29):
   pos=physical(pool+n);out.append([k,b[pos:b.index(0,pos)].hex()])
 return out
with tempfile.TemporaryDirectory() as td:
 w=Path(td); lib,soname=fixture['build_package'](w);base=lib.read_bytes();result={}
 for layout in ('single','R-then-RUN','RUN-then-R','absent'):
  orig=base if layout=='single' else fixture['install_both'](base,15,29) if layout=='R-then-RUN' else fixture['install_both'](base,29,15)
  if layout=='absent':
   sourceRows,_=fixture['dynamic'](base)
   off=next(i for i,t,n in sourceRows if t==29);end=next(i for i,t,n in sourceRows if t==0)
   orig=base[:off]+base[off+16:end+16]+bytes(16)+base[end+16:]
  src=w/'src';src.write_bytes(orig)
  for force in (False,True):
   for label,raw,file in [('literal',b'newpath',False),('file',b'newpath',True),('empty-file',b'',True),('interior',b'newpath\0later',True),('leading',b'\0newpath',True),('raw',b'newpath\0\xfftail',True),('nonutf-argv',b'\xff',False)]:
    filename=os.fsencode(w)+b'/operand-\xff'
    if file:
     with open(filename,'wb') as f:f.write(raw)
    args=([b'--force-rpath'] if force else [])+[b'--set-rpath',b'@'+filename if file else raw,b'--output',os.fsencode(lib),os.fsencode(src)]
    rec=result[str((layout,force,label))]={'source':h(orig),'sourcePaths':paths(orig),'operand':raw.hex()}
    for key in ('previous','candidate'):
     lib.write_bytes(b'SENTINEL');lib.chmod(0o755)
     p=subprocess.run([d/key,*args],capture_output=True)
     b=lib.read_bytes();row=rec[key]={'status':p.returncode,'stdout':p.stdout.hex(),'stderr':p.stderr.hex(),'sha':h(b)}
     assert src.read_bytes()==orig
     if p.returncode:assert b==b'SENTINEL'
     else:
      row['linked']=paths(b);row['mapped']=mapped(b);assert row['linked']==row['mapped']
      row['print']=subprocess.check_output([d/key,'--print-rpath',lib]).hex()
      row['counted-bytes-present']=raw in b
      rows,baseOffset=fixture['dynamic'](b);storage=[]
      for _,kind,index in rows:
       if not kind:break
       if kind in (15,29):
        pos=baseOffset+index
        storage.append([kind,index,b[pos:pos+len(raw)+1].hex(),b[pos:pos+len(raw)+1]==raw+b'\x00'])
      row['selected-storage']=storage
      g=subprocess.run(['./app'],cwd=w,env={'LC_ALL':'C','LD_DEBUG':'bindings'},capture_output=True)
      bindings=[s.split(b'libfixture.so [0] to ',1)[1].split(b' [0]')[0].hex() for s in g.stderr.splitlines() if b'libfixture.so [0] to ' in s and b"answer'" in s]
      row['guest']=[g.returncode,bindings]
      if label in ('literal','file'):
       expected=22 if layout=='RUN-then-R' and force else 42
       assert g.returncode==expected and len(bindings)==1
     assert lib.stat().st_mode&0o777==0o755
    assert rec['previous']==rec['candidate'],(layout,force,label,rec)
 (d/'dual.json').write_text(json.dumps(result,sort_keys=True,indent=2))
