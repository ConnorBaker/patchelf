import hashlib,json,os,struct,sys
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
parser=ArgumentParser(description="Compare named path operations and the provider loaded by each produced GNU library")
parser.add_argument("editor", type=Path,help="editor directory with maintained comparison.py")
parser.add_argument("reference", type=Path)
parser.add_argument("result", type=Path)
parser.add_argument("tools", nargs="+",help="label=/absolute/path/to/patchelf")
parser.add_argument("--identity", action="store_true", help="compare a request for the old spelling, including a forced tag change")
args=parser.parse_args()
sys.path.insert(0,str(args.editor.resolve()/'tests'))
import comparison as c
scratch=TemporaryDirectory(prefix='patchelf-named-path-'); w=Path(scratch.name)/'package'
if not w.exists():
 w.mkdir();c.libraries(w)
 (w/'second').mkdir();c.library(w/'second'/c.OLD,'int package_value(void){return 77;}','-Wl,-soname,'+c.OLD)

data=(w/'original').read_bytes();pool,words,_=c.dynamic(data);sh,step,rs=c.sections(data)
shn=struct.unpack_from('<H',data,62)[0];names=rs[shn]
dy=next(r for r in rs if r[1]==6);st=rs[dy[6]]
word=lambda tag: struct.unpack_from('<Q',data,words[tag][0])[0]
needed=word(1);path=word(29);old=pool[path:].split(b'\0',1)[0]
other=b'NAMED' + b'-'*(len(old)-5)
def source(name,blob):
 p=w/name;p.write_bytes(blob);assert c.run([w/'load',p]).stdout=='17\n';return p
def missing(name,row):
 a=bytearray(data);a[names[4]+row[0]+1]=ord('x');return source(name,a)
def shadow(name,row,raw,kind,hide_pool=False):
 a=bytearray(data);s=list(row);a.extend(b'\0'*(-len(a)%8));s[1],s[4],s[5]=kind,len(a),len(raw);a.extend(raw)
 if hide_pool: a[names[4]+st[0]+1]=ord('x')
 # Move the displaced SHT entry to the end. Its real bytes and all program headers survive.
 a.extend(b'\0'*(-len(a)%8));start=len(a);t=bytearray(a[sh:sh+step*len(rs)]);t.extend(t[step:2*step]);struct.pack_into('<IIQQQQIIQQ',t,step,*s);a.extend(t)
 struct.pack_into('<Q',a,40,start);struct.pack_into('<H',a,60,len(rs)+1)
 return source(name,a)
def cells(*rows):return b''.join(struct.pack('<QQ',k,v) for k,v in rows)
def rows(name,*ls,tail=b''):
 return shadow(name,dy,cells(*ls)+tail,1)
mal=len(pool)
fixtures=[w/'original',missing('no-dynamic',dy),missing('no-dynstr',st),
 shadow('other-pool',st,pool.replace(old,other),3),shadow('same-pool',st,pool,3),
 rows('older-paths',(15,needed),(15,path),(29,path),(15,mal),(29,needed),(14,mal),(1,needed),(0,3),(1,mal)),
 rows('legacy-only',(15,needed),(15,path),tail=b'partial!'),
 rows('needed-fault',(1,needed),(29,path),(1,mal),(0,0)),rows('early-fault',(15,mal),(29,path),(0,0)),
 rows('no-path',(1,needed),(0,0)),shadow('nobits',dy,cells((1,needed),(0,0)),8),
 shadow('nobits-missing-pool',dy,cells((1,needed),(0,0)),8,True)]
def observe(tool,flags,src):
 dest=w/'out';dest.write_bytes(b'prior')
 res=c.run([tool,*flags,'--output',dest,src],ok=False,text=False)
 b=dest.read_bytes()
 rec=[res.returncode,res.stdout.decode().replace(str(w),'<pkg>'),res.stderr.decode().replace(str(w),'<pkg>'),'sentinel' if b==b'prior' else 'same' if b==src.read_bytes() else 'changed']
 if b!=b'prior':
  rec+=[c.run([w/'load',dest],ok=False).stdout.strip(),hashlib.sha256(b).hexdigest(),c.run([args.reference,'--print-rpath',dest],ok=False,text=False).stdout.decode().replace(str(w),'<pkg>')]
  if args.identity:
   _,tags,_=c.dynamic(b);rec.append([tag for tag in tags if tag in (15,29)])
 return rec
request=str(w/'second')
cases={'path':['--print-rpath'],'needed':['--print-needed'],'set':['--set-rpath',request],
       'path+set':['--print-rpath','--set-rpath',request],'path+needed+set':['--print-rpath','--print-needed','--set-rpath',request],
       'abi+path+needed':['--print-os-abi','--print-rpath','--print-needed']}
if args.identity:
 fixtures=[p for p in fixtures if p.name in ("original","same-pool","other-pool")]
 cases={"same":["--set-rpath",old.decode()],
        "printed":["--print-rpath","--set-rpath",old.decode()],
        "kept":["--no-clobber-old-sections","--set-rpath",old.decode()],
        "kept+printed":["--no-clobber-old-sections","--print-rpath","--set-rpath",old.decode()],
        "force":["--force-rpath","--set-rpath",old.decode()]}
tools={"upstream":args.reference,**{k:Path(v).resolve() for k,v in (pair.split("=",1) for pair in args.tools)}}
out={};digests={}
for name,t in tools.items():
 if t.is_file():
  digests[name]=hashlib.sha256(t.read_bytes()).hexdigest()
  out[name]={p.name:{op:observe(t,flags,p) for op,flags in cases.items()} for p in fixtures}
args.result.write_text(json.dumps({'digests':digests,'cases':out},indent=2)+'\n')
scratch.cleanup()
