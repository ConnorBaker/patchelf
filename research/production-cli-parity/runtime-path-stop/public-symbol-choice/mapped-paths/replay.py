import argparse,json,subprocess,hashlib
from pathlib import Path
p=argparse.ArgumentParser()
for k in ['sources','out','editor','client']:p.add_argument('--'+k,required=True,type=Path)
a=p.parse_args();a.out.mkdir()
def r(*args):
 v=subprocess.run(args,capture_output=True,timeout=30)
 return [v.returncode,v.stdout.decode(errors='replace').strip(),v.stderr.decode(errors='replace').strip()]
def h(f):return hashlib.sha256(f.read_bytes()).hexdigest()
out={}
for f in sorted(a.sources.glob('p?m?.so')):
 original=h(f);o={'before':r(a.client,f),'sourceSHA':original};out[f.name]=o
 target=a.out/f.name;target.write_bytes(b'sentinel')
 o['printRemove']=r(a.editor,'--print-rpath','--remove-rpath','--output',target,f)
 if o['printRemove'][0]==0:o['after']=r(a.client,target);o['outputSHA']=h(target)
 else:assert target.read_bytes()==b'sentinel'
 assert h(f)==original
print(json.dumps(out,indent=2))
