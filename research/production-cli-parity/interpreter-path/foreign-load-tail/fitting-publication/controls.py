"""Use glibc itself to distinguish alias values, retargeted fields and unchanged consumers."""
from pathlib import Path
import argparse,json,subprocess,tempfile,struct,sys
p=argparse.ArgumentParser()
for n in ['repo','editor','out']:p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args();srcdir=a.repo/'research/production-cli-parity/interpreter-path/glibc-loader-alias'
sys.path.insert(0,str(srcdir));from replay import interp,named_interp
from fitting import origin
res=[]
with tempfile.TemporaryDirectory(prefix='paired-fit-')as tmp:
 d=Path(tmp);system=Path('/bin/true').read_bytes();_,o,_,z=interp(system);loader=Path(system[o:o+z-1].decode()).resolve()
 for kind,dup,watch in [('stale','A',None),('already-correct','B',None),('differing-original','C',None),('equal-watch','A',7),('changed-watch','A',0),('mapped-watch','A',0),('mapped-equal','A',7)]:
  k=d/kind;k.mkdir();A,B,C=[k/('loader-'+x)for x in 'ABC'];old={'A':A,'B':B,'C':C}[dup];src=k/'source';out=k/'output';c=k/'probe.c'
  c.write_text((srcdir/'lookup.c').read_text()+'\nconst char duplicate[]='+json.dumps(str(old))+';\n')
  subprocess.run(['cc',c,'-o',src,'-ldl','-Wl,--dynamic-linker='+str(A)],check=True)
  b=bytearray(src.read_bytes());ph,_,sa,_=interp(b);address,=[int(l.split()[0],16)for l in subprocess.check_output(['nm','-n',src],text=True).splitlines()if l.split()[-1]=='duplicate'];struct.pack_into('<QQ',b,ph+16,address,address)
  if watch is not None:
   base=struct.unpack_from('<Q',b,32)[0];stride,n=struct.unpack_from('<HH',b,54);sh=next(base+i*stride for i in range(n)if struct.unpack_from('<I',b,base+i*stride)[0]==0x6474e551);at=ph+16+watch
   hload=next(struct.unpack_from('<II6Q',b,base+i*stride) for i in range(n)if struct.unpack_from('<I',b,base+i*stride)[0]==1 and struct.unpack_from('<Q',b,base+i*stride+8)[0]==0)
   struct.pack_into('<II6Q',b,sh,0x60001111,4,0 if kind.startswith('mapped-') else at,hload[3]+at,hload[3]+at,1,1,1)
  src.write_bytes(b);A.symlink_to(loader);B.symlink_to(loader)
  # The probe unlinks its second path before any dlopen. For a B source alias, use C as the unlink target.
  if dup=='B':C.symlink_to(loader)
  probed=(old,C if dup=='B' else B);initial=subprocess.check_output([src,*probed],text=True).splitlines()
  assert initial==['loaded','absent'];A.unlink()
  if B.exists():B.unlink()
  out.write_bytes(b'sentinel');r=subprocess.run([a.editor,'--set-interpreter',B,'--output',out,src],capture_output=True,text=True)
  assert src.read_bytes()==b
  rec=dict(case=kind,originalRegistered=initial,status=r.returncode,diagnostic=r.stderr);res.append(rec)
  if kind in ['changed-watch','mapped-watch']:
   assert r.returncode and out.read_bytes()==b'sentinel';rec['preserved']=True;continue
  assert r.returncode==0
  t=out.read_bytes();_,off,va,size=interp(t);z=str(B).encode()+b'\0'
  assert t[off:off+size]==named_interp(t)[1]==t[origin(t,va,size):origin(t,va,size)+size]==z
  assert va==(address if dup=='B' else sa)
  oldo=origin(b,address,len(str(old))+1);assert t[oldo:oldo+len(str(old))+1]==b[oldo:oldo+len(str(old))+1]
  if watch is not None:
   if kind=='mapped-watch':assert b[at]!=t[at];rec['nominalUnchanged']=b[0]==t[0];rec['mappedChanged']=[b[at],t[at]]
   else:assert b[at]==t[at]
  out.chmod(0o755);B.symlink_to(loader);after=subprocess.check_output([out,A,B],text=True).splitlines();assert after==['absent','loaded'];rec.update(retargeted=va!=address,duplicateRetained=True,registered=after)
a.out.write_text(json.dumps(res,indent=2)+'\n')
