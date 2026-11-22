from paired import *
import re
p=d/'add';a=load(o/'add.json.gz');base=load(prior/'installed.json.gz')['files'];libc=Path(base[14]['path']);assert libc.name.startswith('ld-linux');env={k:v for k,v in os.environ.items() if not k.startswith('LD_') and k!='PATCHELF_DEBUG'}
(p/'libcrypto.so.3').symlink_to(Path(base[28]['path']).parent/'libcrypto.so.3')
api={6:('GC_get_version','int'),15:('curl_version','str'),17:('sqlite3_libversion_number','int'),23:('BZ2_bzlibVersion','str'),27:('OpenSSL_version_num','int'),28:('TLS_method','ptr'),32:('ZSTD_versionNumber','int'),37:('zlibVersion','str'),38:('sqlite3_libversion_number','int'),39:('XML_ExpatVersion','str')}
read="""import ctypes as c,sys,json
x=c.CDLL(sys.argv[1]);f=getattr(x,sys.argv[2]);t=sys.argv[3];f.restype={'int':c.c_ulong,'str':c.c_char_p,'ptr':c.c_void_p}[t];v=f();r={'value':v.decode() if t=='str' else bool(v) if t=='ptr' else v}
try:r['provider']=c.c_int.in_dll(x,'package_observation').value
except ValueError:r['provider']=None
print(json.dumps(r))"""
def invoke(cmd):
 ps=sp.run(cmd,env=env,capture_output=True,timeout=20);return [ps.returncode,ps.stdout.decode(),ps.stderr.decode().replace(str(p),'$PACKAGE')]
res=[]
for i,(symbol,kind) in api.items():
 src=Path(a[i]['path']);prefix=[libc,'--library-path',base[i]['old_text']+':'+str(libc.parent)+':/lib/aarch64-linux-gnu:/usr/lib/aarch64-linux-gnu'] if i in (6,15,17) else []
 for tag in ('source','selected','candidate'):
  if tag!='source' and a[i]['editors'][tag]['exit']:continue
  f=src if tag=='source' else p/f'{i}-{tag}'
  if tag!='source':assert suite.digest(f)==a[i]['editors'][tag]['sha']
  res.append([i,tag,symbol,invoke([*prefix,sys.executable,'-IS','-c',read,f,symbol,kind])])
(p/'libaudit917.so').unlink()
withdraw=invoke([sys.executable,'-IS','-c',read,p/'32-candidate','ZSTD_versionNumber','int'])
put('dso.json.gz',dict(calls=res,withdraw=withdraw))

