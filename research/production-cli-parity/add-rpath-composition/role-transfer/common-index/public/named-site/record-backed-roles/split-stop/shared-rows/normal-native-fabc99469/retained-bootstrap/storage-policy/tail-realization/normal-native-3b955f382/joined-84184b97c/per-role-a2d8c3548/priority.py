from paired import *
import resource
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
w=d/'priority';w.mkdir();shutil.copyfile(d/'qualified/libpkgdep.so',w/'libpkgdep.so')
f=w/'original';f.write_bytes((d/'qualified/entry672').read_bytes())
response=w/'raw';response.write_bytes(b'x\0rest');q={}
for k,argv in [('plain',['--add-rpath','x']),('forced',['--force-rpath','--add-rpath','x']),('print-first',['--print-rpath','--add-rpath','x']),('print-last',['--add-rpath','x','--print-rpath']),('set-soname',['--add-rpath','x','--set-soname','sample']),('os-abi',['--set-os-abi','linux','--add-rpath','x']),('raw',['--add-rpath','@'+str(response)]),('repeat-operand',['--add-rpath','unused','--add-rpath','x']),('missing',['--add-rpath','unavailable']),('other-output-first',['--output',str(w/'ignored'),'--add-rpath','x'])]:
 row={}
 for lab,e in [('841',d/'previous'),('current',ed)]:
  dest=w/'written';dest.write_bytes(b'sentinel');dest.chmod(0o640);st=dest.stat();p=sp.run([e,*argv,'--output',dest,f],capture_output=True,timeout=15)
  ans={'rc':p.returncode,'out':p.stdout.hex(),'err':p.stderr.decode().replace(str(w),'$ROOT'),'sha':suite.digest(dest)}
  if p.returncode:ans['preserved']=dest.read_bytes()==b'sentinel' and st.st_mtime_ns==dest.stat().st_mtime_ns and st.st_mode==dest.stat().st_mode
  else:
   run=sp.run([sys.executable,'-IS','-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).value())',dest],capture_output=True,timeout=8)
   ans['call']=[run.returncode,run.stdout.decode(),run.stderr.decode().replace(str(w),'$ROOT')]
  row[lab]=ans
 q[k]=row
put('priority.json.gz',q)
