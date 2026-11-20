import argparse, json,sys,struct,subprocess,hashlib,shutil
from pathlib import Path
parser=argparse.ArgumentParser()
parser.add_argument("editor", type=Path)
parser.add_argument("work", type=Path)
parser.add_argument("--only-clear", action="store_true")
args=parser.parse_args()
ed,work=args.editor.resolve(),args.work.resolve()
work.mkdir()
d=Path(__file__).resolve().parent
base=work/'fixture';base.mkdir();(base/'old').mkdir();(base/'new').mkdir()
for name in ('consumer.c','api.c','api.map'):shutil.copy(d/name,base/name)
subprocess.run(['cc','-shared','-fPIC','-nostdlib','-Wl,--version-script=api.map','-Wl,-soname,libhiapi.so','-o','old/libhiapi.so','api.c'],cwd=base,check=True)
shutil.copy(base/'old/libhiapi.so',base/'new/libhiapi.so')
subprocess.run(['cc','-shared','-fPIC','-nostdlib','-Wl,--hash-style=both','-Wl,--disable-new-dtags','-Wl,-rpath,$ORIGIN/old','-Lold','-o','source.so','consumer.c','-lhiapi'],cwd=base,check=True)
only_clear=args.only_clear
for k in ('old','new'): (work/k).symlink_to(base/k,target_is_directory=True)
def q(b,p,fmt='<Q'):return struct.unpack_from(fmt,b,p)[0]
def sections(b):
 start=q(b,40);stride,count=struct.unpack_from('<HH',b,58)
 return [(start+i*stride,struct.unpack_from('<II4QII2Q',b,start+i*stride)) for i in range(count)]
def versions(b):
 ss=sections(b);vs=next(s for _,s in ss if s[1]==0x6fffffff);ds=next(s for _,s in ss if s[1]==6)
 addr=next(q(b,off+8) for off in range(ds[4],ds[4]+ds[5],16) if q(b,off)==0x6ffffff0)
 p=q(b,32);w,n=struct.unpack_from('<HH',b,54);ph=[struct.unpack_from('<II6Q',b,p+i*w) for i in range(n)]
 h=next(h for h in ph if h[0]==1 and h[3]<=addr<addr+10<=h[3]+h[5]);f=h[2]+addr-h[3]
 return {'linked':[q(b,vs[4]+2*i,'<H') for i in (1,2)],'loaded':[q(b,f+2*i,'<H') for i in (1,2)]}
def native(p):
 r=subprocess.run([sys.executable,'-c','import ctypes as c,sys;d=c.CDLL(sys.argv[1]);print(d.answer(),d.second_need())',p],capture_output=True,text=True)
 return [r.returncode,r.stdout.strip(),r.stderr]
original=(base/'source.so').read_bytes()
sht,vs=next((p,s) for p,s in sections(original) if s[1]==0x6fffffff)
rows=[]
for name,delta in [('shared',0),('unshared',None),('wrong-symbol',-2),('partial',-1),('aligned-wrong',-2),('misaligned-runtime',-1)]:
 b=bytearray(original)
 if name in ('aligned-wrong','misaligned-runtime'):
  ph=q(b,32);stride,n=struct.unpack_from('<HH',b,54)
  h=next(ph+i*stride for i in range(n) if q(b,ph+i*stride,'<I')==1)
  dst=(q(b,h+32)+7)//8*8
  real=dst-delta
  for k in (32,40):struct.pack_into('<Q',b,h+k,real+vs[5])
  b[real:real+vs[5]]=b[vs[4]:vs[4]+vs[5]]
  struct.pack_into('<QQ',b,sht+16,dst,dst)
  dyn=next(s for _,s in sections(b) if s[1]==6)
  tag=next(off for off in range(dyn[4],dyn[4]+dyn[5],16) if q(b,off)==0x6ffffff0)
  struct.pack_into('<Q',b,tag+8,real)
 elif delta is None:
  ph=q(b,32);stride,n=struct.unpack_from('<HH',b,54)
  h=next(ph+i*stride for i in range(n) if q(b,ph+i*stride,'<I')==1)
  dst=q(b,h+32)
  for k in (32,40):struct.pack_into('<Q',b,h+k,dst+vs[5])
  b[dst:dst+vs[5]]=b[vs[4]:vs[4]+vs[5]]
  struct.pack_into('<Q',b,sht+16,dst)
 else: dst=vs[4]+delta
 struct.pack_into('<Q',b,sht+24,dst)
 inp=work/(name+'.so');inp.write_bytes(b)
 for asks in [['api'],['anchor'],['api','anchor'],['missing']]:
  for force in [False, True]:
   out=work/(name+'-'+'-'.join(asks)+str(force)+'.so');out.write_bytes(b'SENTINEL')
   args=[ed,*(['--force-rpath'] if force else []),*([] if only_clear else ['--set-rpath','$ORIGIN/new']),*[x for key in asks for x in ('--clear-symbol-version',key)],'--output',out,inp]
   cq=subprocess.run(args,capture_output=True,text=True);data=out.read_bytes()
   row=dict(source=name,wanted=asks,force=force,before=versions(b),original=native(inp),rc=cq.returncode,err=cq.stderr,sentinel=data==b'SENTINEL')
   if not cq.returncode: row.update(after=versions(data),guest=native(out),sha=hashlib.sha256(data).hexdigest())
   rows.append(row)
 assert inp.read_bytes()==b
(work/'result.json').write_text(json.dumps(rows,indent=2)+'\n')
for r in rows:
 if not r['force']:print(r['source'],r['wanted'],r['rc'],r.get('after'),r.get('guest'))
