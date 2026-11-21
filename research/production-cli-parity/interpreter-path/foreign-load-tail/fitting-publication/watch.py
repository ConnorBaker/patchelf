"""Re-elect mapped program payloads on the two genuine MIPS interpreter controls."""
import argparse,gzip,json,os,struct,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser()
for n in ['repo','editor','qemu','sysroot','lean','lib','out']:p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args()
def git(name):return gzip.decompress(subprocess.check_output(['git','-C',a.repo,'show','471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/'+name+'.gz']))
def call(*argv,**kwargs):return subprocess.run(argv,capture_output=True,text=True,**kwargs)
with tempfile.TemporaryDirectory() as temp:
 d=Path(temp);root=d/'root';ld=root/'lib';ld.mkdir(parents=True)
 for n in ['libc.so.6','ld.so.1']:(ld/n).symlink_to((a.sysroot/'lib'/n).resolve())
 alias=ld/'ld.xx.1';alias.symlink_to((a.sysroot/'lib/ld.so.1').resolve())
 lib=d/'providers';lib.mkdir()
 for n in ['libfoo','libbar']:(lib/(n+'.so')).write_bytes(git(n))
 def guest(file):
  file.chmod(0o755)
  return call(a.qemu,'-L',root,'-E','LD_LIBRARY_PATH='+str(lib),file).returncode
 b=bytearray(git('source'));b[0x7e0:0x7ed]=b[404:417]
 for off,val in [(0x5c,0x4007e0),(0x60,0x4007e0),(52+4*32+16,2048),(52+4*32+20,2048)]:struct.pack_into('<I',b,off,val)
 runner=a.repo/'research/production-cli-parity/interpreter-path/foreign-load-tail/distinct-origins/WatchFit.lean'
 result=[]
 for offset,valid in [(0x5c,False),(0x5e,True)]:
  struct.pack_into('<8I',b,52+10*32,0x60000099,0x840,0x400000+offset,0x400000+offset,1,1,4,1)
  src=d/'original';out=d/'published';src.write_bytes(b);out.write_bytes(b'sentinel')
  assert guest(src)==46
  r=call(a.editor,'--set-interpreter','/lib/ld.xx.1','--output',out,src)
  assert (r.returncode==0)==valid and src.read_bytes()==b
  paths=[src,out] if valid else [src]
  obs=call(a.lean,'--run',runner,*paths,env=dict(os.environ,LEAN_PATH=str(a.lib)))
  assert not obs.returncode,obs.stderr
  expected=str([(s,[64 if valid else 224]) for s in [65536,32768,16384,8192,4096]])
  assert all('file=[0] mapped='+expected in row for row in obs.stdout.splitlines()) and len(obs.stdout.splitlines())==len(paths)
  if valid:assert guest(out)==46
  else:assert out.read_bytes()==b'sentinel'
  result.append(dict(offset=offset,status=r.returncode,error=r.stderr,sourceGuest=46,targetGuest=46 if valid else None,readings=obs.stdout.splitlines()))
 a.out.write_text(json.dumps(result,indent=2)+'\n')
