from pathlib import Path
import gzip,json,hashlib,re,os,subprocess,sys
z=Path(sys.argv[1]).resolve();repo=sys.argv[2];base=json.load(gzip.open(z/'f176.json.gz'));clone=base['records'];new={};h=lambda b:hashlib.sha256(b).hexdigest()
for n,a in clone.items():
 rel=Path(*n.split('.'));p=z/'src'/rel.with_suffix('.lean')
 if n.startswith('Patchelf'):
  known=subprocess.check_output(['git','-C',repo,'show','f1764a1f:lean/'+str(rel.with_suffix('.lean'))])
  assert h(known)==a['source'],n
  src=p.read_bytes() if p.exists() else known
  physical=len(src.splitlines());nonblank=sum(bool(r.strip()) for r in src.splitlines());source=h(src)
 else:physical,nonblank,source=a['physical'],a['nonblank'],a['source']
 o=z/'lib'/rel.with_suffix('.olean')
 if n not in ['Patchelf.CLI.Flags','Patchelf.Main']:
  assert h(o.read_bytes())==a['olean'] and h(o.with_suffix('.ir').read_bytes())==a['ir'],n
 deps=a['direct']
 if n in ['Patchelf.Main','Patchelf.CLI.Flags']:
  pp=subprocess.check_output([os.environ['SDK']+'/lean','--deps',p],text=True,env=dict(os.environ,LEAN_PATH=str(z/'lib')))
  direct=sorted(Path(x).relative_to(z/'lib').with_suffix('').as_posix().replace('/','.') for x in pp.splitlines() if x.startswith(str(z/'lib')+'/'))
  assert sorted(deps)==direct,(n,deps,direct)
 new[n]=dict(physical=physical,nonblank=nonblank,source=source,direct=deps,olean=h(o.read_bytes()),ir=h(o.with_suffix('.ir').read_bytes()))
stats=lambda d:{'physical':sum(r['physical'] for r in d.values()),'nonblank':sum(r['nonblank'] for r in d.values()),'modules':len(d),'direct':sum(len(r['direct']) for r in d.values())}
out={'parent':stats(clone),'trial':stats(new),'modules':new}
(z/'graph.json.gz').write_bytes(gzip.compress(json.dumps(out,sort_keys=True).encode(),mtime=0))
print(out['parent'],out['trial'])
