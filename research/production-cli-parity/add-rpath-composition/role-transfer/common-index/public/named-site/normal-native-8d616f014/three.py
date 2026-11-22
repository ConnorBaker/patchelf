from paired import *
import runpy,struct
a=runpy.run_path(str(r/'research/production-cli-parity/add-rpath-composition/role-transfer/replay.py'))
observe=a['observe'];sections=a['fixture'].sections
w=d/'three';env={k:v for k,v in os.environ.items() if not k.startswith('LD_')}
def process(f):
 q=sp.run([sys.executable,'-IS','-c',"import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).value())",f],env=env,capture_output=True,timeout=10)
 return [q.returncode,q.stdout.decode(),q.stderr.decode().replace(str(f.parent),'$PKG')]
def readings(f):
 b=f.read_bytes();o=observe(f);dyn=sections(b)['.dynamic'][2]
 o['linkedPathIndices']=[v for t,v in struct.iter_unpack('<QQ',b[dyn[4]:dyn[4]+dyn[5]]) if t in (15,29)]
 return o
out={}
for n in ('source','third','verdefnum'):
 f=w/n;row={'original':suite.digest(f),'before':readings(f),'beforeProcess':process(f)}
 for lab,e in [('selected',selected),('b606',d/'predecessor'),('upstream',kit.REFERENCE),('candidate',ed)]:
  dest=w/(n+'-'+lab);dest.write_bytes(b'sentinel');dest.chmod(0o640);t=dest.stat()
  q=sp.run([e,'--add-rpath','x','--output',dest,f],capture_output=True,timeout=15,env=env)
  z={'status':q.returncode,'stderr':q.stderr.decode(),'stdout':q.stdout.decode(),'sha':suite.digest(dest)}
  if q.returncode==0:z.update(rows=readings(dest),process=process(dest))
  else:z['preserved']=dest.read_bytes()==b'sentinel' and t.st_mtime_ns==dest.stat().st_mtime_ns and t.st_mode==dest.stat().st_mode
  assert suite.digest(f)==row['original']
  row[lab]=z
 out[n]=row
assert out['source']['candidate']['sha']==suite.digest(w/'out54')
m=d/'moved-three';w.rename(m);x=m/'source-candidate'
out['moved']=process(x);(m/'libpkgdep.so').rename(m/'withdrawn');out['withdrawn']=process(x);assert out['moved'][1]=='37\n' and out['withdrawn'][0] and 'libpkgdep.so' in out['withdrawn'][2]
put('three.json.gz',out)
