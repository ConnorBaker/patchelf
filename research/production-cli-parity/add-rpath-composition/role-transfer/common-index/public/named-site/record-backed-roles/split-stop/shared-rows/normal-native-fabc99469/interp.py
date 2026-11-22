from paired import *
import resource,struct
resource.setrlimit(resource.RLIMIT_CORE,(0,0));xs=load(o/'installed.json.gz');ld=Path(xs[14]['path']);bash=Path(xs[2]['path']);data=bytearray(bash.read_bytes());p=struct.unpack_from('<Q',data,32)[0];ent,num=struct.unpack_from('<HH',data,54)
off,sz=next((off,sz)for j in range(num) for t,flags,off,va,pa,sz,mem,al in [struct.unpack_from('<IIQQQQQQ',data,p+ent*j)] if t==3)
sourceinterp=bytes(data[off:off+sz]).split(b'\0')[0].decode();l=d/'ld';raw=os.fsencode(l)+b'\0';assert len(raw)<=sz and Path(sourceinterp).resolve()==ld.resolve()
data[off:off+sz]=raw.ljust(sz,b'\0');app=d/'bash';app.write_bytes(data);app.chmod(0o755)
z={}
env={k:v for k,v in os.environ.items() if not k.startswith('LD_')}
for tag,e in [('original',None),('8d616',d/'previous'),('current',ed),('upstream',kit.REFERENCE)]:
 if l.exists():l.unlink()
 if e:sp.run([e,'--add-rpath',xs[14]['component'],'--output',l,ld],check=True)
 else:shutil.copyfile(ld,l)
 l.chmod(0o755);q=sp.run([app,'--noprofile','--norc','-c','echo "$BASH_VERSION";exit 43'],capture_output=True,env=env,timeout=10)
 z[tag]={'sha':suite.digest(l),'rc':q.returncode,'stdout':q.stdout.decode(),'stderr':q.stderr.decode()}
put('kernel-interpreter.json',{'originalLoader':sourceinterp,'originalBashSHA':suite.digest(bash),'interpreterOffset':off,'allocatedBytes':sz,'outcomes':z})
