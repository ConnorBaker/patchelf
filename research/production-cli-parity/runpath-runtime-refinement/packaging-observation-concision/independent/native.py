"""Cross a mapped GNU hash boundary with a changed PLT selector and duplicate RELRO owner."""
import argparse,hashlib,json,os,shutil,struct,subprocess
from pathlib import Path
ap=argparse.ArgumentParser()
for k in ('fixture','provider','lake','mathlib','parent','candidate','out'):ap.add_argument('--'+k,required=True,type=Path)
a=ap.parse_args();a.out.mkdir(parents=True,exist_ok=False)
sha=lambda b:hashlib.sha256(b).hexdigest()
def mutate(old,duplicate):
 b=bytearray(old); assert b[:6]==b'\x7fELF\x02\x01'
 phoff=struct.unpack_from('<Q',b,32)[0]; ent,num=struct.unpack_from('<HH',b,54)
 owners={}
 for j in range(num):
  pos=phoff+j*ent; typ=struct.unpack_from('<I',b,pos)[0];owners.setdefault(typ,[]).append(pos)
 pos,=owners[2];off=struct.unpack_from('<Q',b,pos+8)[0];length=struct.unpack_from('<Q',b,pos+32)[0]
 ix=[i for i in range(off,off+length,16) if struct.unpack_from('<Q',b,i)[0]==23];slot,=ix
 assert struct.unpack_from('<Q',b,slot+8)[0]==2072;struct.pack_into('<Q',b,slot+8,1376)
 if duplicate:
  rel,=owners[0x6474e552];stack,=owners[0x6474e551]
  b[stack:stack+ent]=b[rel:rel+ent]
 return bytes(b)
def command(build,app,args):
 env={k:os.environ[k] for k in ('HOME','PATH','LANG','LC_ALL','TMPDIR') if k in os.environ};env['LEAN_PATH']=str(build/'imports')
 return subprocess.run([a.lake,'env','lean','-DwarningAsError=true','--run',build/'source'/(app+'.lean'),*args],cwd=a.mathlib,env=env,capture_output=True,text=True,timeout=180)
def native(p,lib):
 p.chmod(0o755)
 return [subprocess.run([p],env=dict(PATH=os.defpath,**({'LD_LIBRARY_PATH':str(lib)} if lib else {}),**({'LD_BIND_NOW':'1'} if x else {})),capture_output=True,timeout=10).returncode for x in (False,True)]
results={}
for name,b in [('normal',a.fixture.read_bytes()),('alternate',mutate(a.fixture.read_bytes(),False)),('duplicate-relro',mutate(a.fixture.read_bytes(),True))]:
 w=a.out/name;w.mkdir();lib=w/'lib';lib.mkdir();shutil.copy2(a.provider,lib/'libboth.so');src=w/'source';src.write_bytes(b);expected=22 if name=='normal' else 11
 n=native(src,lib);assert n==[expected]*2,(name,n);data={'source':sha(b),'source_native':n}
 for label,build in [('old',a.parent),('new',a.candidate)]:
  mid=w/(label+'-middle');end=w/(label+'-removed');sent=b'previous destination'
  for f in (mid,end):f.write_bytes(sent)
  r=command(build,'PackagingAppendMain',[src,'$ORIGIN/lib',mid,end])
  rec=dict(exit=r.returncode,policy=r.stdout.strip(),diagnostic=r.stderr.strip())
  if name=='duplicate-relro':
   assert r.returncode and mid.read_bytes()==end.read_bytes()==sent,rec
   rec['sentinels']=True
  else:
   assert not r.returncode,rec
   triple=[src,mid,end];rd=command(build,'OptionalRoleReadMain',triple);assert not rd.returncode,rd.stderr
   vals=list(map(json.loads,rd.stdout.splitlines()));assert len(vals)==3 and vals[0]==vals[1]==vals[2]
   rec['contents']=[[r[0],sha(bytes(r[1]))] for r in vals[0]['contents']]
   rec['native']=[native(f,lib) for f in triple];assert rec['native']==[[expected]*2]*3
   rec['installed_middle']=native(mid,None);assert rec['installed_middle']==[expected]*2
   rec['files']=[sha(f.read_bytes()) for f in triple]
  data[label]=rec
 assert data['old']==data['new'],name
 results[name]=data
assert results['normal']['new']['contents'][1]!=results['alternate']['new']['contents'][1]
assert results['normal']['new']['contents'][0]==results['alternate']['new']['contents'][0]
(a.out/'results.json').write_text(json.dumps(results,indent=2)+'\n')
