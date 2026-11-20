import argparse,hashlib,json,subprocess,struct,shutil
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('exe','upstream','mipsbe','i386','output'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.output.mkdir(parents=True,exist_ok=False)
sha=lambda b:hashlib.sha256(b).hexdigest()
res={}
for fmt,src in [('mipsbe',a.mipsbe),('i386',a.i386)]:
 b=src.read_bytes(); endian='<' if b[5]==1 else '>'; old=b'libc.so.6';new=b'c.so.6'
 for kind in (1,2,3,4):
  bb=bytearray(b);struct.pack_into(endian+'H',bb,16,kind);d=a.output/(fmt+str(kind));d.mkdir();first=d/'input';first.write_bytes(bb);rec={'source':sha(bb)}
  for sn,exe in [('lean',a.exe),('c',a.upstream)]:
   for request,x,y in [('absent',b'nonexistent',new),('same',old,old),('replace',old,new),('unavailable',old,b'Unstored-x')]:
    target=d/(sn+request);target.write_bytes(b'sentinel')
    r=subprocess.run([exe,'--replace-needed',x,y,'--output',target,first],capture_output=True)
    after=target.read_bytes()
    rec[sn+'-'+request]=dict(exit=r.returncode,err=r.stderr.decode(errors='replace').strip(),same=(after==bb),untouched=after==b'sentinel',sha=sha(after))
  res[fmt+'-'+str(kind)]=rec
print(json.dumps(res,indent=2))
