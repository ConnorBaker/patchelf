from pathlib import Path
import hashlib,json,gzip,subprocess,os
d=Path(__file__).resolve().parent
sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'
b=json.loads((d/'built.json').read_text());parent=json.load(gzip.open(d/'parent.json.gz'));seen={}
def hashed(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def visit(n):
 if n in seen:return
 k=Path(*n.split('.'));s=next(x for x in [d/'change'/k.with_suffix('.lean'),d/'changed'/k.with_suffix('.lean'),d/'modes'/k.with_suffix('.lean'),d/'lean'/k.with_suffix('.lean')] if x.exists())
 o=d/'tier'/k.with_suffix('.olean');r=b[n]
 assert hashed(s)==r['source'] and hashed(o)==r['artifact'],n
 lines=subprocess.check_output([sdk/'lean','--deps',str(s)],env=dict(os.environ,LEAN_PATH=str(d/'tier'))).decode().splitlines()
 deps={'.'.join(Path(f).relative_to(d/'tier').with_suffix('').parts):hashed(Path(f)) for f in lines if Path(f).is_relative_to(d/'tier')}
 assert all(r['direct'].get(i)==j for i,j in deps.items()),n
 seen[n]=dict(source=r['source'],artifact=r['artifact'],physical=r['physical'],direct=deps,retained=parent.get(n,{}).get('artifact')==r['artifact'])
 for i in deps:visit(i)
for n in ['PublicFile','HistoryNames']:visit(n)
(d/'bindings.json.gz').write_bytes(gzip.compress((json.dumps(seen,indent=2)+'\n').encode(),mtime=0))
for n in ['PublicFile','HistoryNames']:
 def cone(k):
  if k in ns:return
  ns.add(k)
  for q in seen[k]['direct']:cone(q)
 ns=set();cone(n);print(n,len(ns),sum(seen[k]['physical'] for k in ns),sum(len(seen[k]['direct']) for k in ns),sum(not seen[k]['retained'] for k in ns))
