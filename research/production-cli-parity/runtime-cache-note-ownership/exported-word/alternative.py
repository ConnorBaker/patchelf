from cases import D,base,load,sections
import subprocess,struct,json,hashlib,os,sys
from pathlib import Path
def filemap(b):
 p,=struct.unpack_from('<Q',b,32);stride,num=struct.unpack_from('<HH',b,54)
 return [dict(index=i,kind=r[0],offset=r[2],va=r[3],filesz=r[5],memsz=r[6],selects=bool(r[3]<=0x30008 and 0x3000c<=r[3]+r[5])) for i in range(num) if (r:=struct.unpack_from('<IIQQQQQQ',b,p+i*stride))[0] in (1,4)]
def describe(f):
 p=subprocess.run([load,'--inhibit-cache',base/'driver',f],capture_output=True,text=True,env={'LD_LIBRARY_PATH':str(load.parent.parent),'LD_DEBUG':'libs','LC_ALL':'C'})
 b=f.read_bytes(); relevant=[l.split('calling init: ')[-1] for l in p.stderr.splitlines() if 'calling init:' in l and 'libdependency.so' in l]
 ds=subprocess.run(['readelf','-dW',f],text=True,capture_output=True,check=True)
 return dict(sha256=hashlib.sha256(b).hexdigest(),count=len(b),rc=p.returncode,answer=p.stdout.strip(),providers=relevant,programs=filemap(b),note_payload=b[0x20000:0x20014].hex(),dynamic=[l.strip() for l in ds.stdout.splitlines() if '(GNU_HASH)' in l or '(RUNPATH)' in l or '(RPATH)' in l])
src=D/'exact-runtime.watch'
mid=D/'owner-hidden.watch'
def hide(f,dest):
 b=bytearray(f.read_bytes());assert b[0x2000c:0x20012]==b'NixOS\0'
 b[0x2000c]=ord('X');dest.write_bytes(b)
hide(src,mid)
already=Path(str(src)+'.changed.cpp')
post=D/'published-then-hide.so'
hide(already,post)
def scrub(old,new):
 b=bytearray(old.read_bytes())
 n,size,_=struct.unpack_from('<III',b,0x20000)
 begin=0x20000+12+((n+3)//4)*4
 assert b[0x2000c:0x20012]==b'XixOS\0' and size==82
 b[begin:begin+size]=bytes(size);new.write_bytes(b)
dry=D/'scrubbed.watch';cleanpost=D/'published-then-scrub.so'
scrub(mid,dry);scrub(post,cleanpost)
if sys.argv[1]=='gen':print(mid,dry,sep='\n')
if sys.argv[1]=='run':
 P=(D/'storepath').read_text().strip()
 for k,t in {'cpp':os.environ['CPP'],'f676':os.environ['F676']}.items():
  for f in (mid,dry): subprocess.run([t,'--set-rpath',P+':'+P,'--output',str(f)+'.changed.'+k,f],check=True)
 fs=[src]+[Path(str(src)+'.changed.'+k) for k in ('f676','acf1','cpp')]+[mid]+[Path(str(mid)+'.changed.'+k) for k in ('f676','acf1','cpp')]+[post,dry]+[Path(str(dry)+'.changed.'+k) for k in ('f676','acf1','cpp')]+[cleanpost]
 rows={f.name:describe(f) for f in fs};(D/'alternatives.json').write_text(json.dumps(rows,indent=2)+'\n')
 for f,r in rows.items():print(f,r['sha256'][:8],r['rc'],r['answer'],r['providers'],[(i['kind'],i['index'],i['offset'])for i in r['programs'] if i['selects']])
 print('roles',*fs)
