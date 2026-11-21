"""Rebind the normal library export and its actual source-qualified ordinary client."""
import argparse,graphlib,gzip,json,os,shutil,subprocess,tempfile
from pathlib import Path
from audit import audit,sha
from enroll import make
p=argparse.ArgumentParser()
for k in ('sdk','repo','parent','input'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();here=Path(__file__).resolve().parent
sdk=a.sdk.resolve()/'bin';os.environ['PATH']=str(sdk)+os.pathsep+os.environ['PATH']
pin='55db459f64512d5ca89a1237f39e88083c83546f'
parent=json.load(gzip.open(here.parent/'selected.json.gz'));lib=json.load(gzip.open(here/'library.json.gz'));public=json.load(gzip.open(here/'public.json.gz'));nodes=public|lib
assert all(lib[n]==public[n] for n in lib.keys()&public.keys())
def sh(args,cwd,**kw):return subprocess.run(args,cwd=cwd,check=True,**kw)
with tempfile.TemporaryDirectory() as tmp:
 d=Path(tmp);w=d/'installed'/'work';w.mkdir(parents=True);os.environ['LEAN_PATH']=str(w)
 for n,r in parent.items():
  s=Path(*n.split('.'))
  for ex,h in {'.lean':r['source'],'.olean':r['artifact'],**r['facets']}.items():
   f=(a.parent/s).with_suffix(ex)
   assert sha(f)==h,(n,ex)
   if n not in nodes:continue
   g=(w/s).with_suffix(ex);g.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(f,g)
 for n,r in nodes.items():
  if n in parent:continue
  s=Path(*n.split('.')).with_suffix('.lean');path=w/s;path.parent.mkdir(exist_ok=True,parents=True)
  path.write_bytes(subprocess.check_output(['git','-C',a.repo.resolve(),'show',pin+':lean/'+s.as_posix()]))
 sh(['patch','-s','-p1','-i',here/'public.patch'],w)
 changed=set()
 for n in graphlib.TopologicalSorter({n:z['imports'] for n,z in nodes.items()}).static_order():
  z=nodes[n];f=Path(*n.split('.')).with_suffix('.lean');assert sha(w/f)==z['source'],n
  if n in parent and z['source']==parent[n]['source'] and not changed.intersection(z['imports']):continue
  changed.add(n);sh(['lean','-o',f.with_suffix('.olean'),f],w)
 assert audit(w,lib,'Patchelf')==lib
 assert audit(w,public)==public
 # Normal library-only client and separated research consumer.
 for n in ['LibraryClient','SourceClient','Enrollment','QualifiedCases']:
  shutil.copyfile(here/(n+'.lean'),w/(n+'.lean'))
 src=d/'source.elf';shutil.copyfile(a.input,src)
 assert sha(src)=='abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70'
 make(src,d/'installed');(d/'join').mkdir()
 import importlib.util
 spec=importlib.util.spec_from_file_location('fixturelib',here.parent/'fixtures.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
 m.extents(src,d/'join')
 for n,log in [('LibraryClient','library-client.log'),('SourceClient',None),('Enrollment','enrollment.log'),('QualifiedCases','qualified-cases.log')]:
  r=sh(['lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],w,capture_output=True,text=True)
  if log:assert r.stdout==(here/log).read_text(),n
 for n in ['LibraryClient','SourceClient']:sh(['leanchecker',n],w)
 print(f'Verified {len(lib)} installed library, {len(public)} certified public, {len(nodes)} distinct modules; {len(changed)} freshly compiled.')
