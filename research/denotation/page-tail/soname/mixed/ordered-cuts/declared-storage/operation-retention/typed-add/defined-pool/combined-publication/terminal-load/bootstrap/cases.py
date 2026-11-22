from pathlib import Path
import hashlib, json, os, shutil, subprocess, struct, sys
w,sdk=map(Path,sys.argv[1:])
rev=(w/'generic.rev').read_text().strip()
env=dict(os.environ,LEAN_PATH=str(w/rev/'lib'))
runner=[sdk/'lean','--run',w/'GenericMain.lean']
cases=w/'general';cases.mkdir(exist_ok=True)
def action(argv):
 p=subprocess.run(argv,env=env,capture_output=True,text=True)
 return [p.returncode,p.stdout,p.stderr]
def meta(p):
 if not p.exists():return None
 return dict(sha=hashlib.sha256(p.read_bytes()).hexdigest(),mode=oct(p.stat().st_mode&0o777),mtime=p.stat().st_mtime_ns)
def same(a,b):return a==b
def write(name,x): rec[name]=x;(w/'generic-cases.json').write_text(json.dumps(rec,indent=2));print(name,x['run'][0],flush=True)
rec={}
for name,original,flags,desttype,enroll in [
 ('long','orig',['--force-rpath','--set-rpath','$ORIGIN/../lib'],'existing',True),
 ('short','orig',['--force-rpath','--set-rpath','GLIBC_PRIVATE'],'new',True),
 ('run','orig',['--set-rpath','/x'],'inplace',True),
 ('stripped','profiles/stripped',['--force-rpath','--set-rpath','$ORIGIN/../lib'],'existing',True),
 ('identity','orig',['--force-rpath','--set-rpath',''],'existing',True),
 ('after-stop','frameCases/inactive',['--force-rpath','--set-rpath',''],'new',True),
 ('invalid-source','candidate',['--print-rpath'],'existing',True),
 ('read-only','orig',['--print-rpath'],'inplace',True),
 ('osabi','orig',['--set-os-abi','linux'],'new',True),
 ('ordinary-short','orig',['--force-rpath','--set-rpath','GLIBC_PRIVATE'],'existing',False)]:
 src=cases/(name+'.src');dest=src if desttype=='inplace' else cases/(name+'.out');shutil.copyfile(w/original,src);src.chmod(0o751)
 if desttype=='new': dest.unlink(missing_ok=True)
 if desttype=='existing':dest.write_bytes(b'SENT');dest.chmod(0o640)
 before=meta(src),meta(dest)
 run=action(runner+[src if enroll else 'unregistered']+flags+(['--output',dest] if desttype!='inplace' else [])+[src])
 after=meta(src),meta(dest)
 case=dict(run=run,source=meta(src)['sha'],sourceUnchanged=same(before[0],after[0]),destinationUnchanged=same(before[1],after[1]),out=after[1],sourceMode=after[0]['mode'])
 if run[0]:assert case['sourceUnchanged'] and case['destinationUnchanged']
 if name=='osabi' and run[0]==0:
  bash=Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash')
  case['native']=[action([dest,'--version']),action([dest,'--verify',bash]),action([dest,bash,'-c','exit 43'])];case['differing']=[i for i,(a,b) in enumerate(zip(src.read_bytes(),dest.read_bytes())) if a!=b]
 write(name,case)
for direction in ['loaderFirst','loaderSecond']:
 d=cases/direction;loader=d/'one'/'same.so';fwd=d/'two'/'same.so'
 for src,dst in [(w/'orig',loader),(w/'forwarder/original',fwd)]:
  dst.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(src,dst);dst.chmod(0o755)
 old=meta(loader),meta(fwd)
 files=[loader,fwd] if direction=='loaderFirst' else [fwd,loader]
 run=action(runner+[loader,'--force-rpath','--set-rpath','$ORIGIN/../lib']+files)
 new=meta(loader),meta(fwd);assert run[0]==1 and old[0]==new[0]
 assert (old[1]==new[1])==(direction=='loaderFirst')
 write(direction,dict(run=run,loaderUnchanged=old[0]==new[0],forwarderUnchanged=old[1]==new[1],forwarder=new[1]))
