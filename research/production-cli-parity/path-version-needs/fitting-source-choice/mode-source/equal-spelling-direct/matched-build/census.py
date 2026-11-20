import os,json,hashlib,gzip,subprocess,concurrent.futures,argparse
from pathlib import Path
from functools import cache
args=argparse.ArgumentParser()
for k in ('sdk','product','sources','imports','out'):args.add_argument('--'+k,required=True,type=Path)
args.add_argument('--override',action='append',default=[],help='module=source')
args.add_argument('roots',nargs='+')
c=args.parse_args(); overrides={k:Path(v) for k,v in (s.split('=',1) for s in c.override)}
@cache
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
suffixes=['.olean','.olean.private','.olean.server','.ir']
@cache
def facets(p):return {s:sha(p.with_suffix(s)) for s in suffixes if p.with_suffix(s).exists()}
def node(n):
 rel=Path(*n.split('.')).with_suffix('.lean'); f=c.sources/rel; cat='research'
 if n in overrides:f=overrides[n];cat='product' if n.startswith('Patchelf.CLI.') else 'research'
 elif not f.exists():f=c.product/rel;cat='product'
 if not f.exists():f=c.product/'.lake/packages/Cli'/rel;cat='Cli'
 deps={};sdk={}
 for ln in subprocess.check_output([c.sdk/'bin/lean','--deps',f],env={**os.environ,'LEAN_PATH':str(c.imports)},text=True).splitlines():
  p=Path(ln)
  if p.is_relative_to(c.sdk):sdk[str(p.relative_to(c.sdk))]=sha(p);continue
  dep='.'.join(p.relative_to(c.imports).with_suffix('').parts);deps[dep]=facets(p)
 b=f.read_bytes();fs=facets(c.imports/rel.with_suffix('.olean'));assert '.olean'in fs,n
 return n,dict(category=cat,sourceSha=sha(f),facets=fs,direct=deps,sdk=sdk,physical=len(b.splitlines()),nonblank=sum(bool(x.strip()) for x in b.splitlines()))
a={};todo=set(c.roots)
while todo:
 with concurrent.futures.ThreadPoolExecutor(6) as ex:a.update(ex.map(node,sorted(todo)))
 todo={d for r in a.values() for d in r['direct']}-a.keys()
def cone(roots):
 seen=set()
 def go(x):
  if x not in seen:
   seen.add(x)
   for d,h in a[x]['direct'].items():assert a[d]['facets']==h;go(d)
 for n in roots:go(n)
 return seen
def cost(roots):
 s=cone(roots)
 return {cat:[len(z),sum(a[n]['physical'] for n in z),sum(a[n]['nonblank'] for n in z)] for cat in ('all','product','research','Cli') for z in [[n for n in s if cat=='all' or a[n]['category']==cat]]}
c.out.mkdir(exist_ok=True,parents=True);(c.out/'sources.json.gz').write_bytes(gzip.compress(json.dumps(a,sort_keys=True,separators=(',',':')).encode(),mtime=0))
(c.out/'cost.json').write_text(json.dumps({'roots':{r:cost([r]) for r in c.roots},'union':cost(c.roots),'bindings':sum(len(cone([n]))-1 for n in a),'direct':sum(len(r['direct']) for r in a.values())},indent=2)+'\n')
