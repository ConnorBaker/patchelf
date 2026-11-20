from pathlib import Path
import hashlib, json, os, struct, subprocess, sys
def run(c,e=None):
 p=subprocess.run(c,capture_output=True,text=True,env=e)
 return [p.returncode,p.stdout.strip(),p.stderr.strip()]
d=Path(sys.argv[1]); d.mkdir(parents=True,exist_ok=True); src=Path(sys.argv[2]); editor=Path(sys.argv[3]); providers=Path(sys.argv[4]); alt=Path(sys.argv[5])
(d/'providers').symlink_to(providers)
sh=struct.unpack_from('<Q',src.read_bytes(),40)[0]
def field(b,i,off,fmt): return struct.unpack_from('<'+fmt,b,sh+64*i+off)[0]
def write(b,i,off,fmt,n): struct.pack_into('<'+fmt,b,sh+64*i+off,n)
def cstr(b,i):return b[i:b.index(0,i)].decode()
def observe(b):
 def pool(i):
  p=field(b,i,24,'Q');return b[p:p+field(b,i,32,'Q')]
 ver=pool(7);v,c,provider,aux,n=struct.unpack_from('<HHIII',ver); strings=pool(field(b,7,40,'I')); ptr=aux; names=[]
 if field(b,field(b,7,40,'I'),4,'I')!=3:return {'linkKind':field(b,field(b,7,40,'I'),4,'I'),'revision':v,'count':c}
 for _ in range(c):
  h,flags,ordinal,idx,advance=struct.unpack_from('<IHHII',ver,ptr);names.append([cstr(strings,idx),h,flags,ordinal]);ptr+=advance
 ds=pool(field(b,13,40,'I'))
 def active(rows):
  for tag,val in struct.iter_unpack('<QQ',rows):
   if tag==0:break
   if tag==1:yield val
 return {'revision':v,'count':c,'sectionInfo':field(b,7,44,'I'),'linkKind':3,
 'provider':cstr(strings,provider),'auxiliary':names,'linkedNeeded':[cstr(ds,idx) for idx in active(pool(13))]}
r={}; pristine=src.read_bytes()
assert hashlib.sha256(pristine).hexdigest()=='55444970cf04f83865aeec71fbc237ca0879b2bed9b7bbc9108ad47d6de429f3'
assert hashlib.sha256(editor.read_bytes()).hexdigest()=='01658aed2b0877ba9d62a23e91e7a640658e6791e0a65ad7f8f37405d2e8d4db'
def native(p):
 return run([sys.executable,'-c','import ctypes,sys;x=ctypes.CDLL(sys.argv[1]);print(x.answer(),x.second_need())',p],dict(os.environ,LD_LIBRARY_PATH=str(alt)))
for role,di,vi in [('version-only',5,16),('both-linked',16,16),('self',5,7)]:
 b=bytearray(pristine); pool=bytes(b[0xa00:0xa9c]);assert pool.count(b'libhiapi.so')==1
 new=pool.replace(b'libhiapi.so',b'libstapi.so');new=new[:86]+bytes(len(new)-86);off=0x11000;assert not any(b[off:off+len(new)]);b[off:off+len(new)]=new
 s=field(b,19,24,'Q')+field(b,16,0,'I');assert b[s:s+9]==b'.comment\0';b[s:s+9]=b'.auxstr\0\0'
 for k,f,x in [(4,'I',3),(8,'Q',0),(24,'Q',off),(32,'Q',len(pool)),(48,'Q',1),(56,'Q',0)]:write(b,16,k,f,x)
 write(b,7,40,'I',vi);write(b,13,40,'I',di)
 file=d/(role+'.so');file.write_bytes(b);dest=d/(role+'.out');dest.write_bytes(b'sentinel')
 cmd=run([editor,'--force-rpath','--set-rpath','$ORIGIN/providers','--output',dest,file]); row={'command':cmd,'files':{}}
 for p in [file]+([dest] if cmd[0]==0 else []):
  bb=p.read_bytes();guest=native(p)
  row['files'][p.suffix]={'sha256':hashlib.sha256(bb).hexdigest(),'linked':observe(bb),'guest':guest,'key':bb.count(b'sdfjjsa4m5m5pddbg7qqd7zymszfpnm3')}
 row['untouchedDestination']=dest.read_bytes()==b'sentinel';r[role]=row
assert r['version-only']['command'][0]==0
for role in ['both-linked','self']:
 assert r[role]['command'][0]==1 and r[role]['untouchedDestination']
assert r['both-linked']['files']['.so']['linked']['linkedNeeded']==['libstapi.so']
assert r['both-linked']['files']['.so']['linked']['provider']=='libstapi.so'
src=d/'both-linked.so'
bb=bytearray(src.read_bytes()); pool=field(bb,5,24,'Q'); path=pool+69
want=b'$ORIGIN/providers'
assert bb[path:path+len(want)]==want
end=bb.index(0,path); stop=path+len(want)
bb[stop:end]=bytes([0])+b'X'*(end-stop-1)
for base in [0x20000,0x30000]:
 assert struct.unpack_from('<QQ',bb,base+16)==(29,69)
 struct.pack_into('<Q',bb,base+16,15)
out=d/'both-feasible.so';out.write_bytes(bb)
def lean(file,*operands):
 return run([sys.argv[6],'-j1','-DwarningAsError=true','--run',file,*operands],dict(os.environ,LEAN_PATH=sys.argv[7]))
read=Path(__file__).resolve().parents[2]/'consumer-controls/ReadRoles.lean'
check=lean(read,src,out)
assert check[0]==0 and '(false, (true, (true, (true, (true, true))))) Except.ok ()' in check[1],check
guest=native(out);assert guest[:2]==[0,'35 99']
assert bb.count(b'sdfjjsa4m5m5pddbg7qqd7zymszfpnm3')==0
assert hashlib.sha256(bb).hexdigest()=='29d1a074216d012a52913c2b7bd96ba921a76d1ae645df7930ad7d88bef363ce'
r['feasible']={'sha256':hashlib.sha256(bb).hexdigest(),'linked':observe(bb),'guest':guest,'check':check[1].replace(str(out),'both-feasible.so')}
r['original']=hashlib.sha256(pristine).hexdigest();r['editor']=hashlib.sha256(editor.read_bytes()).hexdigest()
probe=lean(Path(__file__).parent/'Providers.lean',d/'version-only.so',d/'version-only.out',src,out,d/'self.so')
assert probe[0]==0 and probe[1].count('libstapi.so')==4 and probe[1].count('libhiapi.so')==40
assert 'invalid section VERNEED extent or pool' in probe[1]
r['actualVersionProviderReads']=probe[1].splitlines()
print(json.dumps(r,indent=2))
