from pathlib import Path
import json,struct,hashlib,os,sys,subprocess,gzip
d,s=map(Path,sys.argv[1:]);env=dict(os.environ,LEAN_PATH=str(d/'trial/lib')); request='$ORIGIN/../lib/independently-relocated/private-directory'
source=Path(json.loads((d/'cases.json').read_bytes())['36']).read_bytes()
def geometry(b):
 off=struct.unpack_from('<Q',b,40)[0];n=struct.unpack_from('<H',b,60)[0]
 sec=[struct.unpack_from('<IIQQQQIIQQ',b,off+64*i) for i in range(n)]
 t=next(q for q in sec if q[1]==6);pool=sec[t[6]];ver=next(q for q in sec if q[1]==0x6ffffffd)
 pos=next(i for i in range(t[4],t[4]+t[5],16) if struct.unpack_from('<Q',b,i)[0] in (15,29))
 name=bytes(b[pool[4]:pool[4]+pool[5]]).index(b'LIBFFI_BASE_8.0\0')
 return t,pool,ver,pos,name
def emit(name,b):
 p=d/name;p.write_bytes(b);return p
def act(src,req,label):
 out=d/(label+'.out');out.write_bytes(b'sentinel')
 a=subprocess.run([s/'lean','--run',d/'Public.lean','--force-rpath','--set-rpath',req,'--output',out,src],env=env,capture_output=True,text=True)
 return dict(source=hashlib.sha256(src.read_bytes()).hexdigest(),cli=a.returncode,error=a.stderr,sha=hashlib.sha256(out.read_bytes()).hexdigest(),sentinel=out.read_bytes()==b'sentinel'),out
t,pool,ver,row,name=geometry(source);alias=bytearray(source);struct.pack_into('<Q',alias,row+8,name)
src=emit('aliased-ffi',alias);v,out=act(src,request,'alias');assert v['cli']==0,v
phase={'alias':v};v['liveNamePhysicalOccurrences']=out.read_bytes().count(b'LIBFFI_BASE_8.0\0')
script='''import ctypes as c,sys
lib=c.CDLL(sys.argv[1]);rt=c.CDLL(None)
rt.dlvsym.restype=c.c_void_p;rt.dlvsym.argtypes=(c.c_void_p,c.c_char_p,c.c_char_p)
print(bool(rt.dlvsym(lib._handle,b'ffi_call',b'LIBFFI_BASE_8.0')))
'''
for l,f in [('before',src),('after',out)]:v[l+'VersionLookup']=subprocess.check_output([sys.executable,'-c',script,f],text=True).strip()
orig=bytearray(out.read_bytes());tab,pool2,ver2,_,idx=geometry(orig)
damaged=bytearray(orig);damaged[pool2[4]+idx]=ord('X');bad=emit('damaged-version',damaged)
badName=bad.read_bytes().count(b'LIBFFI_BASE_8.0\0')
for label,target in [('unaltered',out),('alteredName',bad)]:
 z=subprocess.run([s/'lean','--run',d/'Negative.lean',src,target,request],env=env,text=True,capture_output=True,check=True)
 phase[label]=dict(checked=z.stdout.strip(),versionLookup=subprocess.check_output([sys.executable,'-c',script,target],text=True).strip(),sha=hashlib.sha256(target.read_bytes()).hexdigest())
assert phase['alteredName']['checked']!=phase['unaltered']['checked'] and phase['alias']['afterVersionLookup']=='True',phase
malformed=bytearray(alias);struct.pack_into('<H',malformed,ver[4],2);v2,_=act(emit('malformed-def',malformed),request,'malformed');phase['malformed']=v2
trailer=b'TYPED-PACKAGE-EOF-AUDIT';v3,o3=act(emit('ffi-tail',source+trailer),request,'trailer');phase['trailer']=dict(v3,exact=o3.read_bytes().endswith(trailer))
(d/'adverse.json').write_text(json.dumps(phase,indent=2));print(phase)
