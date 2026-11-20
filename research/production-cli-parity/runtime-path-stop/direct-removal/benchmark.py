"""Generate complete ELF files with ordinary headers; time the old and direct real removers."""
from pathlib import Path
import hashlib,json,os,stat,struct,subprocess,sys
bench,work=map(lambda p:Path(p).resolve(),sys.argv[1:])
work.mkdir()
c=work/'empty.c';c.write_text('static const int marker = 37;\n')
records=[]
for n in [8,64,256,768]:
 template=work/f'base-{n}.so'
 subprocess.run(['gcc','-shared','-nostdlib','-fPIC','-Wl,-s,-rpath,$ORIGIN','-Wl,--spare-dynamic-tags='+str(n+3),c,'-o',template],check=True)
 orig=bytearray(template.read_bytes());ph=struct.unpack_from('<Q',orig,32)[0]
 idx=next(ph+j*56 for j in range(struct.unpack_from('<H',orig,56)[0]) if struct.unpack_from('<I',orig,ph+56*j)[0]==2)
 pos,cap=struct.unpack_from('<Q',orig,idx+8)[0],struct.unpack_from('<Q',orig,idx+32)[0]
 original=[]
 for i in range(pos,pos+cap,16):
  row=struct.unpack_from('<QQ',orig,i)
  if row[0]==0:break
  original.append(row)
 path=next(r for r in original if r[0]==29);old=[r for r in original if r!=path]
 for placement in ['first','last']:
  # Repeated DT_BIND_NOW entries are a read/compaction stressor; no ABI generality follows.
  body=old+[(24,0)]*n
  allrows=([path]+body if placement=='first' else body+[path])+[(0,0)]
  assert len(allrows)*16<=cap
  data=bytearray(orig)
  for j,row in enumerate(allrows):struct.pack_into('<QQ',data,pos+j*16,*row)
  src=work/f'{placement}-{n}.so';src.write_bytes(data)
  before=subprocess.run([sys.executable,'-c','import ctypes,sys;ctypes.CDLL(sys.argv[1])',src],capture_output=True)
  times={'previous':[],'direct':[]};hashes=set()
  for mode in ['previous','direct','direct','previous','previous','direct']:
   out=work/f'{placement}-{n}-{mode}.so'
   cmd=subprocess.run([bench,mode,src,out],capture_output=True,text=True,check=True)
   times[mode].append(int(cmd.stdout.strip()))
   hashes.add(hashlib.sha256(out.read_bytes()).hexdigest())
  assert len(hashes)==1
  after=subprocess.run([sys.executable,'-c','import ctypes,sys;ctypes.CDLL(sys.argv[1])',out],capture_output=True)
  assert before.returncode==after.returncode==0
  records.append(dict(added=n,activeSource=len(body)+1,order=placement,fileBytes=len(data),nanoseconds=times,
                      source=hashlib.sha256(data).hexdigest(),output=hashes.pop(),dlopen=[before.returncode,after.returncode]))
  print(n,placement,times,flush=True)
(work/'results.json').write_text(json.dumps(records,indent=2)+'\n')
