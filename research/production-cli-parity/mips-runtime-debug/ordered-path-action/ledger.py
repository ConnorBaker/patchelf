from pathlib import Path
import sys,subprocess as sp,hashlib,gzip,json,os,concurrent.futures as F
repo,srcs,lib,base,sdk,dest=map(lambda s:Path(s).absolute(),sys.argv[1:7]);rev=sys.argv[7]
old=json.load(gzip.open(base));env=dict(os.environ,LEAN_PATH=str(lib),PATH=str(sdk/'bin')+':'+os.environ['PATH'])
H=lambda b:hashlib.sha256(b).hexdigest()
def read(n):
 f=Path(*n.split('.'));p=(srcs/f).with_suffix('.lean')
 b=p.read_bytes()
 if n.startswith('Cli.'):assert H(b)==old[n]['source'], n
 else:assert b==sp.check_output(['git','-C',repo,'show',f'{rev}:lean/{f.as_posix()}.lean']),n
 raw=sp.check_output(['lean','--deps',p],env=env,text=True).splitlines()
 im={}
 for v in raw:
  x=Path(v).absolute()
  if x.is_relative_to(sdk/'lib/lean'):continue
  k='.'.join(x.relative_to(lib).with_suffix('').parts);im[k]=H(x.read_bytes())
 assert im.keys()==old[n]['imports'].keys(),n
 return n,dict(source=H(b),olean=H((lib/f).with_suffix('.olean').read_bytes()),ir=H((lib/f).with_suffix('.ir').read_bytes()),imports=im,physical=len(b.splitlines()),nonblank=sum(bool(l.strip()) for l in b.splitlines()))
with F.ThreadPoolExecutor(max_workers=6) as ex:reg=dict(ex.map(read,old))
for r in reg.values():assert all(reg[k]['olean']==v for k,v in r['imports'].items())
dest.write_bytes(gzip.compress(json.dumps(reg,sort_keys=True).encode(),mtime=0))
print(rev,len(reg),sum(len(v['imports']) for v in reg.values()),sum(v['physical'] for v in reg.values()),sum(v['nonblank'] for v in reg.values()),'verified')
