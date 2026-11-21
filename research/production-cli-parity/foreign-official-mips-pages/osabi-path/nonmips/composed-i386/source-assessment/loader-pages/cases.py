import argparse,hashlib,json,os,struct,subprocess,sys,tempfile
from pathlib import Path
def inputs(root):
 src=subprocess.check_output(['git','-C',root,'show','2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'])
 sources={'original':src}
 def words(src,offset,fmt,*xs):
  b=bytearray(src);struct.pack_into(fmt,b,offset,*xs);return bytes(b)
 for key,off,x in [('rx8',144,8192),('rw8-invalid',176,8192),('rw8-valid',176,8192)]:
  b=words(src,off,'<I',x)
  if key=='rw8-valid':
   cut=1336; old=struct.unpack_from('<I',b,32)[0]; b=words(b,32,'<I',old+4096)
   for pos in [52+32*i+4 for i in range(8)]+[old+40*i+16 for i in range(38)]:
    value=struct.unpack_from('<I',b,pos)[0]
    if value>=cut: b=words(b,pos,'<I',value+4096)
   b=b[:cut]+bytes([1])+bytes(4095)+b[cut:]
  sources[key]=b
 sources['shadow4']=words(src,276,'<8I',1,1100,0x8048000+1100,0x8048000+1100,1,1,5,4096)
 sources['os9']=words(src,7,'B',9)
 for mach,key in [(40,'arm'),(8,'mips')]:
  sources[key]=words(src,18,'<H',mach)
 return sources
def go(args,work):
 sources=inputs(args.repo)
 cases=[(k,pg,force,'$ORIGIN/libs',k not in ('arm','mips','os9')) for k in sources for pg in (4096,8192) for force in [False,True]]
 cases += [('original',8192,False,'X'*2750,True),('original',33_554_432,False,'$ORIGIN/libs',True),('original',2048,False,'$ORIGIN/libs',True)]
 ds={}
 for key,src in sources.items():
  f=work/key;f.write_bytes(src)
 (work/'Driver.lean').write_text('import Patchelf.Main\n')
 for key,pg,force,txt,grouped in cases:
  out=work/'target';out.write_bytes(b'sentinel');out.chmod(0o640)
  argv=['--page-size',str(pg)]+(['--force-rpath'] if force else [])+['--set-rpath',txt]+(['--set-os-abi','linux'] if grouped else [])+['--output',str(out),str(work/key)]
  cmd=([args.lean,'--run','Driver.lean'] if args.lean else [args.native])+argv
  r=subprocess.run(cmd,cwd=work,env=dict(os.environ,LEAN_PATH=str(args.lib)),capture_output=True)
  b=out.read_bytes();rec=dict(code=r.returncode,err=r.stderr.decode().strip(),hash=hashlib.sha256(b).hexdigest(),size=len(b))
  assert (work/key).read_bytes()==sources[key] and out.stat().st_mode&0o777==0o640
  if r.returncode:assert b==b'sentinel',rec
  else:
   rec['loads']=[list(x) for x in struct.iter_unpack('<8I',b[52:52+32*8]) if x[0]==1]
   rec['path']=subprocess.check_output(['readelf','-dW',out],text=True).split('path: [')[-1].split(']')[0]
   if key=='original' and pg==8192 and len(txt)<200: (args.out.parent/f'out-{args.out.stem}-{force}').write_bytes(b)
  ds[f'{key}-{pg}-{force}-len{len(txt)}']=rec
 return ds
if __name__=='__main__':
 p=argparse.ArgumentParser()
 for k in ['repo','lean','lib','native','out']:p.add_argument('--'+k,type=Path)
 a=p.parse_args()
 with tempfile.TemporaryDirectory() as t: a.out.write_text(json.dumps(go(a,Path(t)),indent=2)+'\n')
