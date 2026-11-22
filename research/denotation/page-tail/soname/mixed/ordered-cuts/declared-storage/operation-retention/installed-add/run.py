from pathlib import Path
import os,json,subprocess as sp,sys,threading,time,tempfile
from concurrent.futures import ThreadPoolExecutor
from scan import geom,h
d=Path(__file__).resolve().parent
lean=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin/lean'
refs=Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf'
request='$ORIGIN/libaudit917.so'
env={k:v for k,v in os.environ.items() if not k.startswith('LD_') and k!='PATCHELF_DEBUG'}|dict(LEAN_PATH=str(d/'upper'))
exe={'old':[d/'old'],'up':[refs],'new':[lean,'--run',d/'MainOnly.lean']}
assert h(refs.read_bytes())=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261' and h((d/'old').read_bytes())=='301d185fffaee3da2342a61c22d9dbd75d58fe49202905b8cafa1931538ae3b8'
apis={'libzstd.so.1.5.7':('ZSTD_versionNumber','int'),'libz.so.1.3.2':('zlibVersion','str'),'libbz2.so.1.0.8':('BZ2_bzlibVersion','str'),'libexpat.so.1.12.1':('XML_ExpatVersion','str'),'libsqlite3.so.3.53.2':('sqlite3_libversion_number','int'),'libsqlite3.so.3.53.3':('sqlite3_libversion_number','int'),'libssl.so.3':('TLS_method','ptr'),'libcrypto.so.3':('OpenSSL_version_num','int'),'libcurl.so.4.8.0':('curl_version','str')}
def lib(f,api):
 script="""import ctypes as c,sys,json
a=c.CDLL(sys.argv[1]);f=getattr(a,sys.argv[2]);t=sys.argv[3];f.restype={'int':c.c_ulong,'ptr':c.c_void_p,'str':c.c_char_p}[t];v=f();x={'value':v.decode() if t=='str' else bool(v) if t=='ptr' else v}
try:x['provider']=c.c_int.in_dll(a,'package_observation').value
except ValueError:x['provider']=None
print(json.dumps(x))"""
 ps=sp.run([sys.executable,'-IS','-c',script,f,*api],capture_output=True,env=env,timeout=8)
 return [ps.returncode,ps.stdout.decode().strip(),ps.stderr.decode().splitlines()[-1:] ]
def one(t):
 i,x=t;src=Path(x['path']);b=src.read_bytes();assert h(b)==x['sha'];g=geom(b);api=apis.get(src.name)
 y={'path':str(src),'sha':x['sha'],'size':len(b),'source':g,'editors':{}}
 if api:y['sourceCall']=lib(src,api)
 with tempfile.TemporaryDirectory(dir=d) as tmp:
  w=Path(tmp);(w/'libaudit917.so').hardlink_to(d/'libaudit917.so')
  for k,cmd in exe.items():
   f=w/(k+'.so');f.write_bytes(b'unchanged-file');before=f.stat();start=time.monotonic()
   try:p=sp.run([*cmd,'--add-needed',request,'--output',f,src],capture_output=True,env=env,timeout=100)
   except sp.TimeoutExpired:y['editors'][k]={'timeout':100};continue
   val=f.read_bytes();v={'exit':p.returncode,'seconds':round(time.monotonic()-start,3),'sha':h(val),'stderr':p.stderr.decode(errors='replace'),'stdout':p.stdout.decode(errors='replace')};y['editors'][k]=v
   if p.returncode:
    v['sentinel']=val==b'unchanged-file' and f.stat().st_mtime_ns==before.st_mtime_ns
   else:
    o=geom(val);v['observed']=o;v['requested']=all(len(g[t])==len(o[t]) and all(b[0]==[[1,request]]+a[0] for a,b in zip(g[t],o[t])) for t in ['section','mapped'])
    if api:v['call']=lib(f,api)
  assert h(src.read_bytes())==x['sha']
 (d/('row-%02d.json'%i)).write_text(json.dumps(y));print(i,src.name,{k:(v.get('exit'),v.get('requested'),v.get('seconds')) for k,v in y['editors'].items()},flush=True)
rows=list(enumerate(json.loads((d/'corpus.json').read_text())))
with ThreadPoolExecutor(2) as pool:list(pool.map(one,rows))
