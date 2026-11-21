from pathlib import Path as P
import argparse,gzip,json,hashlib,os,subprocess as sp
ap=argparse.ArgumentParser()
for k in ('repo','sdk','lib','destination'):ap.add_argument(k,type=P)
ap.add_argument('--cases',nargs='*',type=P,default=[])
ap.add_argument('--fresh-product',type=P)
a=ap.parse_args();r,sdk,lib,d=map(P.resolve,(a.repo,a.sdk,a.lib,a.destination))
d.mkdir(exist_ok=False,parents=True);here=P(__file__).resolve().parent; parent=here.parent
g=lambda *x:sp.check_output(['git','-C',r,*x]);reg=json.loads(gzip.decompress((here/'graph.json.gz').read_bytes()));sup=json.loads((parent/'support.json').read_text());H=lambda b:hashlib.sha256(b).hexdigest()
env=dict(os.environ,LEAN_PATH=str(d)+':'+str(lib),PATH=str(sdk/'bin')+':'+os.environ['PATH'])
def run(*x):sp.run(x,cwd=d,env=env,check=True)
order='NoteMemoryView ProjectedSpellingPool ReadWindow Fields HeaderProjection TableProjection MipsRowScan DefaultFit CapacityInclusion ProjectedHeaders ScalarOnly OldFields RoomShape TapeDefinitions Schedule RowFields Rows Source PublicDebug Joined Literal Exit Referent RunProof'.split()
records={}
if a.fresh_product:
 product=json.loads(gzip.decompress(a.fresh_product.read_bytes()))
 original=json.loads(gzip.decompress((parent/'product.json.gz').read_bytes()))
 assert original.keys()==product.keys()
 for n,v in product.items():
  assert original[n]['source']==v['source'] and original[n]['imports'].keys()==v['imports'].keys(),n
  f=lib/P(*n.split('.'))
  assert H(f.with_suffix('.olean').read_bytes())==v['olean'] and H(f.with_suffix('.ir').read_bytes())==v['ir'],n
  assert all(product[k]['olean']==h for k,h in v['imports'].items()),n
 records.update(product)
for n in order:
 rec=reg[n];src=g('show',sup['revision']+':'+sup['source'][n]) if n in sup['source'] else ((here if (here/(n+'.lean')).exists() else parent)/(n+'.lean')).read_bytes();assert H(src)==rec['source'],n
 (d/(n+'.lean')).write_bytes(src)
 deps=sp.check_output(['lean','--deps',str(d/(n+'.lean'))],cwd=d,env=env,text=True).splitlines()
 project={}
 for v in deps:
  f=P(v).resolve()
  if f.is_relative_to(sdk/'lib/lean'): continue
  owner=d if f.is_relative_to(d) else lib
  k='.'.join(f.relative_to(owner).with_suffix('').parts)
  project[k]=H(f.read_bytes())
  assert project[k]==(records[k]['olean'] if a.fresh_product else rec['imports'][k]),k
 assert project.keys()==rec['imports'].keys(),n
 run('lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
 actual=H((d/(n+'.olean')).read_bytes())
 if not a.fresh_product: assert actual==rec['olean'],n
 records[n]=dict(source=rec['source'],olean=actual,imports=project)
(d/'proof-bindings.json.gz').write_bytes(gzip.compress(json.dumps({n:records[n] for n in order},sort_keys=True).encode(),mtime=0))
for n in ['Exit','Literal','Rows','OldFields','Schedule','Referent','CapacityInclusion','DefaultFit']:run('leanchecker',n)
if a.cases:run('lean','--run','RunProof.lean',*(p.resolve() for p in a.cases))
