import gzip,json,hashlib,subprocess,os
from pathlib import Path
D=Path(__file__).resolve().parent;P=D.parent/'role-transport';R=Path('/home/connorbaker/Packages/patchelf-lean-rebased');F=D/'public-frozen';F.mkdir(exist_ok=True);(F/'lib').mkdir(exist_ok=True);(F/'source').mkdir(exist_ok=True)
ledger=json.load(gzip.open(D/'OrdinaryCacheSource-bindings.json.gz'));sources={};facets={};sha=lambda b:hashlib.sha256(b).hexdigest()
for n,r in ledger.items():
 if (p:=D/'source'/f'{n}.lean').is_file():b=p.read_bytes()
 elif (p:=P/'packet/source'/f'{n}.lean').is_file():b=p.read_bytes()
 elif (p:=(P/'lib').joinpath(*n.split('.')).with_suffix('.lean')).is_file():b=p.read_bytes()
 else:b=subprocess.check_output(['git','show','c326f2bad8e2cdefff446e7c8ed096d463d9a195:lean/'+n.replace('.','/')+'.lean'],cwd=R)
 assert sha(b)==r['source'],('source',n);sources[n]=b.decode()
 q=None
 for base in [D/'lib',P,P/'lib']:
  test=base.joinpath(*n.split('.')).with_suffix('.olean')
  if test.is_file():q=test;break
 assert q and sha(q.read_bytes())==r['artifact'],n
 variants={}
 for suffix in ['.olean','.olean.private','.olean.server','.ir']:
  f=q.with_suffix(suffix)if suffix in['.olean','.ir']else Path(str(q)+suffix[len('.olean'):])
  if f.is_file():
   variants[suffix]=sha(f.read_bytes());dest=(F/'lib').joinpath(*n.split('.')).with_suffix(suffix)
   dest.parent.mkdir(exist_ok=True,parents=True);os.link(f.resolve(),dest)
 facets[n]=variants
for n in ['sources','facets']:
 with gzip.GzipFile(filename=str(F/(n+'.json.gz')),mode='wb',mtime=0)as f:f.write(json.dumps(locals()[n],sort_keys=True).encode())
for n in ['OrdinaryCacheSource-bindings.json.gz','EraseAfterSource-bindings.json.gz','audit-public.log','OrdinaryCacheSource-kernel.log','EraseAfterSource-kernel.log','public-sdk-bindings.json']:(F/n).write_bytes((D/n).read_bytes())
for name in ['CacheAfterSource','NoteCollection','RetainedNoteSource','EraseAfterSource','OrdinaryCacheSource','BothGuards','DependencyRows','DependencyDirect','RolePrimary','Primary','FilePrefix','PublicationSuffix','WriteSuffix']:(F/'source'/f'{name}.lean').write_bytes((D/'source'/f'{name}.lean').read_bytes())
receipt=dict(product='c326f2bad8e2cdefff446e7c8ed096d463d9a195',root='OrdinaryCacheSource',project_modules=len(ledger),physical=sum(r['physical']for r in ledger.values()),edges=sum(len(r['deps'])for r in ledger.values()),facets=sum(map(len,facets.values())),source_sha256={n:r['source']for n,r in ledger.items()},runtime_change=False,native_build=False)
(F/'receipt.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n');print(F);print({k:v for k,v in receipt.items()if k!='source_sha256'})
