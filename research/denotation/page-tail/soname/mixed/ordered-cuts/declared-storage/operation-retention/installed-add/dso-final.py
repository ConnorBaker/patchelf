from pathlib import Path
import os,sys,json,subprocess as sp,hashlib
d=Path(__file__).resolve().parent
rows=[json.loads((d/f'row-{i:02d}.json').read_text()) for i in range(42)]
cs={i:json.loads((d/f'shared-{i:02d}.json').read_text()) for i in [6,15,17,23,27,28,32,37,38,39]}
if (d/'dso-final.json').exists() and (d/'withdraw.json').exists():sys.exit(0)
api={6:('GC_get_version','int'),15:('curl_version','str'),17:('sqlite3_libversion_number','int'),23:('BZ2_bzlibVersion','str'),27:('OpenSSL_version_num','int'),28:('TLS_method','ptr'),32:('ZSTD_versionNumber','int'),37:('zlibVersion','str'),38:('sqlite3_libversion_number','int'),39:('XML_ExpatVersion','str')}
ld=Path(rows[14]['path']);res=[]
for i,(symbol,ty) in api.items():
 if cs[i]['exit']:continue
 src=Path(rows[i]['path']);out=d/f'previous/{i}-new'
 assert hashlib.sha256(out.read_bytes()).hexdigest()==cs[i]['sha']
 prefix=[str(ld),'--library-path',json.loads((d/'corpus.json').read_text())[i]['old_text']+':'+str(ld.parent)+':/lib/aarch64-linux-gnu:/usr/lib/aarch64-linux-gnu'] if i in [6,15,17] else []
 for f in [src,out]:
  snippet="""import ctypes as c,sys,json
x=c.CDLL(sys.argv[1]);f=getattr(x,sys.argv[2]);ty=sys.argv[3];f.restype={'int':c.c_ulong,'ptr':c.c_void_p,'str':c.c_char_p}[ty];v=f();y={'value':v.decode() if ty=='str' else bool(v) if ty=='ptr' else v}
try:y['provider']=c.c_int.in_dll(x,'package_observation').value
except ValueError:y['provider']=None
print(json.dumps(y))"""
  p=sp.run([*prefix,sys.executable,'-IS','-c',snippet,f,symbol,ty],capture_output=True,env={k:v for k,v in os.environ.items() if not k.startswith('LD_')})
  res.append([i,'source' if f==src else 'output',symbol,p.returncode,p.stdout.decode(),p.stderr.decode()])
(d/'dso-final.json').write_text(json.dumps(res,indent=2)+'\n')
import tempfile
with tempfile.TemporaryDirectory(dir=d) as temp:
 t=Path(temp);target=t/'libzstd.so';target.hardlink_to(d/'previous/32-new');provider=t/'libaudit917.so';provider.hardlink_to(d/'libaudit917.so')
 ctl=[]
 for present in [True,False]:
  if not present:provider.unlink()
  p=sp.run([sys.executable,'-IS','-c',"import ctypes as c,sys;d=c.CDLL(sys.argv[1]);print(d.ZSTD_versionNumber(),c.c_int.in_dll(d,'package_observation').value)",target],env={k:v for k,v in os.environ.items() if not k.startswith('LD_')},capture_output=True)
  ctl.append([p.returncode,p.stdout.decode(),p.stderr.decode().replace(temp,'$PACKAGE')])
 assert ctl[0][0]==0 and ctl[0][1]=='10507 917\n' and ctl[1][0]!=0 and 'libaudit917.so' in ctl[1][2]
 (d/'withdraw.json').write_text(json.dumps(ctl,indent=2))
