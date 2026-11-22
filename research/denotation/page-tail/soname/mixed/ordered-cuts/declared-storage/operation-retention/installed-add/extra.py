from pathlib import Path
import os,sys,subprocess as sp,json,hashlib
d=Path(__file__).resolve().parent;rows=json.loads((d/'corpus.json').read_text())
ld=Path(next(r['path'] for r in rows if r['path'].endswith('ld-linux-aarch64.so.1')))
libp=str(ld.parent)+':/lib/aarch64-linux-gnu:/usr/lib/aarch64-linux-gnu'
e={k:v for k,v in os.environ.items() if not k.startswith('LD_')}
p=d/'previous/libaudit917.so';p.exists() or p.hardlink_to(d/'libaudit917.so')
activity=[]
script="""import ctypes as c,sys
x=c.CDLL(sys.argv[1]);f=getattr(x,sys.argv[2]);f.restype={'str':c.c_char_p,'int':c.c_ulong}[sys.argv[3]];print(f());
try:print(c.c_int.in_dll(x,'package_observation').value)
except ValueError:print('absent')"""
for i,(symbol,kind) in {15:('curl_version','str'),17:('sqlite3_libversion_number','int'),6:('GC_get_version','int')}.items():
 for tag,f in [('source',Path(rows[i]['path'])),('old',d/'previous'/f'{i}-old'),('up',d/'previous'/f'{i}-up')]:
  x=sp.run([ld,'--library-path',rows[i]['old_text']+':'+libp,sys.executable,'-IS','-c',script,f,symbol,kind],env=e,capture_output=True)
  activity.append([i,tag,symbol,x.returncode,x.stdout.decode(),x.stderr.decode()])
(d/'nix-loads.json').write_text(json.dumps(activity,indent=2)+'\n')
