import gzip,json,hashlib,os,subprocess as sp,sys
from pathlib import Path
d,p=map(Path,sys.argv[1:]); base=json.load(gzip.open(p/'ledger.json.gz')); out={}
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
for n,b in base.items():
 f=Path(*n.split('.'));s=d/'src'/f.with_suffix('.lean');o=d/'lib'/f.with_suffix('.olean')
 lines=s.read_bytes().splitlines(); out[n]=dict(source=sha(s),olean=sha(o),physical=len(lines),nonblank=sum(bool(x.strip()) for x in lines))
for n,r in out.items():
 deps=base[n]['direct']
 if r['source']!=base[n]['source']:
  actual=sp.check_output(['lean','--deps',n+'.lean'],cwd=d/'src',text=True).splitlines()
  assert {'.'.join(Path(k).relative_to(d/'lib').with_suffix('').parts) for k in actual if k.startswith(str(d/'lib')+'/')}==set(deps),n
 r['direct']={k:out[k]['olean'] for k in deps}
def subset(n,o):
 if n not in o:
  o.add(n)
  for other in out[n]['direct']:subset(other,o)
cost={}
for n in ['FinalVersions','LinkedVersionSpans','CacheModeUseful','CacheModeWitness']:
 seen=set();subset(n,seen);cost[n]=[len(seen),*[sum(m[k]['physical'] for k in seen) for m in [base,out]]]
print(json.dumps(cost,indent=2));(d/'cost.json').write_text(json.dumps(cost,indent=2)+'\n')
with gzip.GzipFile(str(d/'new-ledger.json.gz'),'wb',mtime=0) as g:g.write(json.dumps(out,sort_keys=True).encode())
