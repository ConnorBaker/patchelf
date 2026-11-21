import argparse,hashlib,json,struct,subprocess,tempfile,os
from pathlib import Path as P
p=argparse.ArgumentParser();p.add_argument('editor',type=P);p.add_argument('qemu',type=P);p.add_argument('syslib',type=P);a=p.parse_args()
def h(b):return hashlib.sha256(b).hexdigest()
def info(f):
 b=f.read_bytes();off=struct.unpack_from('<I',b,28)[0];n=struct.unpack_from('<H',b,44)[0];es=struct.unpack_from('<H',b,42)[0]
 rows=[struct.unpack_from('<8I',b,off+i*es) for i in range(n)]
 loads=[r for r in rows if r[0]==1]
 valid=all(r[4]<=r[5] and r[1]+r[4]<=len(b) and (r[7]<=1 or r[1]%r[7]==r[2]%r[7]) for r in loads)
 dy=next(r for r in rows if r[0]==2)
 return dict(size=len(b),sha=h(b),dynamic=dy[2],loadValid=valid)
with tempfile.TemporaryDirectory() as t:
 t=P(t);out={}
 for n in ['ordinary','large','add-needed-anchor','add-needed-anchor-stripped']:
  f=P('data')/n; out[n]=[]
  for i,name in enumerate(['libfoo.so','libbar.so','libfoo.so']):
   d=t/(n+str(i));q=subprocess.run([a.editor,'--add-needed',name,'--output',d,f],capture_output=True)
   if q.returncode:out[n].append(dict(rc=q.returncode,err=q.stderr.decode()));break
   r=info(d)
   for mode in ['lazy','eager']:
    env={'LC_ALL':'C','PATH':'/usr/bin:/bin'}
    if mode=='eager':env['LD_BIND_NOW']='1'
    g=subprocess.run([a.qemu,a.syslib/'ld-linux.so.2','--inhibit-cache','--library-path',str(P('data').resolve())+':'+str(a.syslib),d],capture_output=True,env=env);r[mode]=[g.returncode,g.stdout.decode(),g.stderr.decode().replace(str(d),'EDITED')]
   out[n].append(r);f=d
 print(json.dumps(out,sort_keys=True,indent=2))
