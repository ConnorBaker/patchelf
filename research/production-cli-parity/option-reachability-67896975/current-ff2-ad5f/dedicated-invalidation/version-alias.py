from pathlib import Path
import struct,subprocess,os,json,hashlib
p=Path(__file__).parent;b=bytearray((p/'cpp-cache').read_bytes());end='<'if b[5]==1 else'>';u=lambda off:struct.unpack_from(end+'I',b,off)[0];h=lambda off:struct.unpack_from(end+'H',b,off)[0]
po=u(28);so=u(32);pn=h(44);sn=h(48)
ph=lambda i:struct.unpack_from(end+'IIIIIIII',b,po+i*32)
sh=lambda i:struct.unpack_from(end+'IIIIIIIIII',b,so+i*40)
def backing(va):
 for i in range(pn):
  x=ph(i)
  if x[0]==1 and x[2]<=va<x[2]+x[4]:return x[1]+va-x[2]
 raise ValueError(va)
dyn=next(sh(i)for i in range(sn)if sh(i)[1]==6)
need=next(o for o in range(dyn[4],dyn[4]+dyn[5],8)if u(o)==0x6ffffffe)
old=backing(u(need+4));provider=u(old+4);aux=old+u(old+8)
sec=next(sh(i)for i in range(sn)if sh(i)[1]==7 and sh(i)[4]==0x30000)
record=sec[4];desc=record+20
b[desc:desc+16]=struct.pack(end+'HHIII',1,1,provider,16,0);b[desc+16:desc+32]=b[aux:aux+16];struct.pack_into(end+'I',b,desc+16+12,0);struct.pack_into(end+'I',b,need+4,sec[3]+20)
ip=p/'version-alias.so';ip.write_bytes(b);op=p/'version-alias.out';op.write_bytes(b'SENTINEL');op.chmod(0o640)
lean='/tmp/patchelf-lean-toolchains/lean-4.29.1-linux_aarch64/bin/lean';r=subprocess.run([lean,'--run','FlagsCheck.lean','--remove-needed','libfoo.so','--output',str(op),str(ip)],cwd=p,env=dict(os.environ,LEAN_PATH=str(p/'imports')),capture_output=True)
z={'rc':r.returncode,'stderr':r.stderr.decode(),'sentinel':op.read_bytes()==b'SENTINEL','mode':oct(op.stat().st_mode&0o777),'sourceSHA':hashlib.sha256(b).hexdigest()};(p/'version-alias.json').write_text(json.dumps(z,indent=2)+'\n');print(z)
