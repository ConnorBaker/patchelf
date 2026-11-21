import hashlib,json,gzip,subprocess as sp,pathlib,sys,os,time
from graphlib import TopologicalSorter
p=pathlib.Path
donor,output,git,sdk,catalog=p(sys.argv[1]),p(sys.argv[2]),p(sys.argv[3]),p(sys.argv[4]),p(sys.argv[5])
rev=sys.argv[6]
inv=json.loads(gzip.decompress(catalog.read_bytes()))
H=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
output.mkdir(exist_ok=True)
for m in TopologicalSorter({k:v['direct']for k,v in inv.items()}).static_order():
 r=inv[m];fn=p(*m.split('.'));source=fn.with_suffix('.lean');old=(donor/source).read_bytes()
 assert H(old)==r['source'],source
 new=sp.check_output(['git','-C',git,'show',rev+':lean/'+str(source)])if m.startswith('Patchelf')else old
 target=output/source;target.parent.mkdir(exist_ok=True,parents=True);target.write_bytes(new)
 changed=new!=old or bool(seen.intersection(r['direct']))
 for suffix,expected in r['facets'].items():
  file=fn.with_suffix(suffix);data=(donor/file).read_bytes();assert H(data)==expected,file
  if not changed:(output/file).write_bytes(data)
 if changed:
  seen.add(m)
  print('build',m,flush=True)
  sp.run([sdk/'lean','-j1','-DmaxHeartbeats=200000','-DwarningAsError=true','-o',fn.with_suffix('.olean'),source],cwd=output,env=dict(os.environ,LEAN_PATH=str(output)),check=True)
 r['direct']={k:inv[k]['facets']['.olean']for k in r['direct']}
 r['source']=H(new);r['facets']={s:H((output/fn.with_suffix(s)).read_bytes())for s in r['facets']}
 r['physical']=len(new.splitlines());r['nonblank']=sum(bool(l.strip())for l in new.splitlines())
(output.parent/'product.gz').write_bytes(gzip.compress(json.dumps(inv,sort_keys=True).encode(),mtime=0))
print(len(inv),len(seen),sum(r['physical']for r in inv.values()),sum(r['nonblank']for r in inv.values()),flush=True)
