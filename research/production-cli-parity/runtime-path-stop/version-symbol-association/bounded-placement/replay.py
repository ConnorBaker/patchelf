"""Check the installed provider and both halves of the overlap separately."""
from pathlib import Path
import argparse,ctypes,hashlib,json,os,struct,subprocess,sys
p=argparse.ArgumentParser()
for key in ('editor','matched','tail','tls','output'):p.add_argument(key,type=Path)
a=p.parse_args()
a.output.mkdir()
def guest(f):
 q=subprocess.run([sys.executable,'-c','import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).answer())',f],capture_output=True,text=True,env={k:v for k,v in os.environ.items() if k!='LD_LIBRARY_PATH'})
 return [q.returncode,q.stdout.strip(),q.stderr]
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def versym(f):
 b=f.read_bytes();ph,=struct.unpack_from('<Q',b,32);sw,n=struct.unpack_from('<HH',b,54)
 hs=[struct.unpack_from('<II6Q',b,ph+sw*i) for i in range(n)]
 d=next(h for h in hs if h[0]==2)
 for off in range(d[2],d[2]+d[5],16):
  tag,v=struct.unpack_from('<QQ',b,off)
  if tag==0x6ffffff0:
   h=next(h for h in hs if h[0]==1 and h[3]<=v<v+10<=h[3]+h[5]);return [v,b[h[2]+v-h[3]:h[2]+v-h[3]+10].hex()]
  if tag==0:break
 raise ValueError("missing VERSYM")
rows=[]
for label,src in [('disjoint',a.matched/'disjoint.so'),('equal',a.matched/'overlap.so'),('tail',a.tail),('tls',a.tls/'overlap.so')]:
 d=(a.output/label);d.mkdir();src=src.resolve()
 for name in ['old','new']: (d/name).symlink_to(src.parent/name,target_is_directory=True)
 initial=sha(src)
 for force in [False,True]:
  for printing in [False,True]:
   args=[a.editor.resolve(),*(['--force-rpath'] if force else []),*(['--print-rpath'] if printing else []),'--set-rpath','$ORIGIN/new','--output']
   out=d/f'{force}-{printing}.so';re=d/f'{force}-{printing}-repeat.so'
   records=[]
   for inp,dst in [(src,out),(out,re)]:
    dst.write_bytes(b'sentinel')
    cmd=subprocess.run([*args,dst,inp],capture_output=True,text=True)
    records.append([cmd.returncode,cmd.stdout,cmd.stderr])
    if cmd.returncode:break
   row=dict(source=label,force=force,printing=printing,initial=initial,original=guest(src),commands=records,versionsBefore=versym(src))
   if records[0][0]==0:
    row.update(edited=sha(out),guest=guest(out),versions=versym(out),identity=re.exists() and sha(out)==sha(re),printed=subprocess.check_output([args[0],'--print-rpath',out],text=True).strip())
   rows.append(row)
 assert sha(src)==initial
(a.output/'receipt.json').write_text(json.dumps(rows,indent=2)+'\n')
for r in rows:print(r['source'],r['force'],r['printing'],r['commands'][0],r.get('guest'),r.get('identity'))
