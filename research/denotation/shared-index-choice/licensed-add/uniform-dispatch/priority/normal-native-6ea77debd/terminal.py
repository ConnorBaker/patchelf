from paired import *
import struct
u=r/'research/denotation/shared-index-choice/licensed-add/uniform-dispatch'
w=d/'term';srcs=['terminal-physical','terminal-nobits','terminal-pht','terminal-pht-file'];out={};pairs=[]
def ph(f):
 b=f.read_bytes();p=struct.unpack_from('<Q',b,32)[0];sz,n=struct.unpack_from('<HH',b,54)
 return [list(struct.unpack_from('<IIQQQQQQ',b,p+i*sz)) for i in range(n) if struct.unpack_from('<I',b,p+i*sz)[0] in (1,2)]
def live(f):
 p=sp.run([sys.executable,'-IS',u/'priority/live.py',f],capture_output=True,timeout=10)
 return [p.returncode,p.stdout.decode().strip(),p.stderr.decode().replace(str(w),'$WORK')]
for name in srcs:
 src=w/name;sha=suite.digest(src);v={'src':sha,'srcLive':live(src),'originalPrograms':ph(src),'editors':{}};out[name]=v
 for lab,exe in [('a2d8',d/'a2d8'),('c4',selected),('candidate',ed),('upstream',kit.REFERENCE)]:
  dst=w/(name+'.'+lab);dst.write_bytes(b'sentinel');dst.chmod(0o640);st=dst.stat()
  q=sp.run([exe,'--add-rpath','x','--output',dst,src],capture_output=True)
  res={'rc':q.returncode,'stdout':q.stdout.hex(),'stderr':q.stderr.decode(),'sha':suite.digest(dst)}
  if q.returncode:res['preserved']=dst.read_bytes()==b'sentinel' and st.st_mode==dst.stat().st_mode and st.st_mtime_ns==dst.stat().st_mtime_ns
  else:
   b=dst.read_bytes();res.update(live=live(dst),programs=ph(dst),oldCell=b[65400:65408].hex(),phtBytes=b[128:130].hex())
   pairs.append(src.name+'='+dst.name)
   if lab=='candidate': assert res['sha']==load(d/'expected.json')[name][1]
  assert suite.digest(src)==sha;v['editors'][lab]=res
put('terminal.json.gz',out)
sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'
l=d/'product/lean/.lake';env=os.environ|{'LEAN_PATH':str(l/'build/lib/lean')+':'+str(l/'packages/Cli/.lake/build/lib/lean')}
q=sp.run([sdk/'lean','--run',d/'Roots.lean',*pairs],cwd=w,env=env,capture_output=True,text=True)
(o/'roots.txt').write_text(q.stdout+q.stderr);assert q.returncode==0,(q.stdout,q.stderr)
