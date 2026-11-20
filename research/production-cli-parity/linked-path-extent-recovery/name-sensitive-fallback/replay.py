import argparse, hashlib, json, os, struct, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('source','world','tool','out'):p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args();a.out.mkdir()
orig=a.source.read_bytes();assert hashlib.sha256(orig).hexdigest()=='0381b7429cb97428c64f8401a0757a10bee934d58574f7ccfe09cf57b8aaadb3'
sh=struct.unpack_from('<Q',orig,40)[0]
def go(*args):
 r=subprocess.run(args,capture_output=True,cwd=a.world,timeout=30)
 return [r.returncode,r.stdout.decode().strip(),r.stderr.decode().strip()]
results={}
for rename in (False,True):
 for label,where in [('original',None),('size',sh+21*64+32),('size-high',sh+21*64+33),('tag',64976),('tag-high',64977)]:
  b=bytearray(orig)
  if rename:
   i,j=sh+6*64,sh+26*64
   b[i:i+4],b[j:j+4]=b[j:j+4],b[i:i+4]
  if where is not None:struct.pack_into('<QQQQQ',b,64+56*6+8,where,0,0,1,1)
  n=('conventional-' if rename else 'decoy-')+label;src=a.out/n;src.write_bytes(b);src.chmod(0o755)
  dest=a.out/(n+'-set');dest.write_bytes(b'sentinel');dest.chmod(0o755)
  r=results[n]={'input':hashlib.sha256(b).hexdigest(),'before':go(src,'--version'),'set':go(a.tool,'--set-rpath','GLIBCXX_3.4.32','--output',dest,src)}
  if r['set'][0]:assert dest.read_bytes()==b'sentinel'
  else:
   o=dest.read_bytes();r.update(output=hashlib.sha256(o).hexdigest(),watch=[b[where],o[where]] if where is not None else None,after=go(dest,'--version'))
  assert src.read_bytes()==b
print([(k,v['set'][0],v.get('watch'),v.get('after',['',''])[1]) for k,v in results.items()])
(a.out/'results.json').write_text(json.dumps(results,indent=2)+'\n')
