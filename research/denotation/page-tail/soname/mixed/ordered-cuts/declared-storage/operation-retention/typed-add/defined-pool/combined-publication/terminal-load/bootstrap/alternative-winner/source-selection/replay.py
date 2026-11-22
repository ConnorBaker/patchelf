"""Rebuild the enrolled ordinary selector on a fully bound 15113183 VM, including its prior public proofs."""
from pathlib import Path
import os,sys,hashlib,json,gzip,subprocess as sp,runpy,tempfile,shutil,tarfile
Q=Path(__file__).resolve().parent; B=Q.parents[1];repo,sdk,donor=map(lambda p:Path(p).resolve(),sys.argv[1:])
sha=lambda b:hashlib.sha256(b).hexdigest();pins=json.loads((Q/'bindings.json').read_text());lower=json.load(gzip.open(B/'bindings.json.gz'))['modules'];research=next(x for x in Q.parents if x.name=='research')
assert sha((B/'bindings.json.gz').read_bytes())==pins['donor']
def source(name):
 return sp.check_output(['git','-C',repo,'show',pins['base']+':'+name])
def run(*args,**kw):return sp.run([str(a) for a in args],check=True,**kw)
for name,r in lower.items():
 m=Path(*name.split('.'))
 if name.startswith('Patchelf.'):assert sha(source('lean/'+str(m)+'.lean'))==r['source'],name
 for ext,d in r['facets'].items():assert sha((donor/m.with_suffix(ext)).read_bytes())==d,(name,ext)
with tempfile.TemporaryDirectory(prefix='ordinary-entry-') as td:
 w=Path(td);u=w/'upper';project=w/'src';env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(w)+':'+str(u),'PYTHONDONTWRITEBYTECODE':'1'}
 (w/'version').write_bytes(source('version'))
 for k,r in lower.items():
  m=Path(*k.split('.'))
  if k in pins['changes']:
   p=project/m.with_suffix('.lean');p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(source('lean/'+str(m)+'.lean'))
  else:
   for ext in r['facets']:
    dst=u/m.with_suffix(ext);dst.parent.mkdir(parents=True,exist_ok=True);dst.symlink_to(donor/m.with_suffix(ext))
 run('patch','-p2','-i',Q/'selection.patch',cwd=project,stdout=sp.DEVNULL)
 for n,src in [('BootstrapPath.lean',next(research.rglob('pathless-contract/BootstrapPath.lean'))),('FinalClosure.lean',B/'FinalClosure.lean'),('Site.lean',B/'Site.lean')]:shutil.copyfile(src,w/n)
 for name in ('EntryObservation','SelectionLaw','BitCommand','Last'):shutil.copyfile(Q/(name+'.lean'),w/(name+'.lean'))
 run('patch','-p1','-i',Q/'closure.patch',cwd=w,stdout=sp.DEVNULL)
 for name in ['Patchelf.CLI.Flags','Patchelf.Main','BootstrapPath','FinalClosure','Site','EntryObservation','SelectionLaw']:
  pp=name.startswith('Patchelf.');cwd=project if pp else w;reg=u if pp else w;f=Path(*name.split('.'));dst=reg/f.with_suffix('.olean');dst.parent.mkdir(parents=True,exist_ok=True)
  assert sha((cwd/f.with_suffix('.lean')).read_bytes())==pins['changes'][name]['src']
  arg=f.with_suffix('.lean')
  run(sdk/'lean','-DwarningAsError=true','-o',dst,arg,cwd=cwd,env=env)
  ds=sp.check_output([sdk/'lean','--deps',arg],cwd=cwd,env=env,text=True).splitlines()
  actual=[]
  for item in ds:
   loc=Path(item)
   if loc.is_relative_to(u):actual.append(str(loc.relative_to(u)).removesuffix('.olean').replace('/','.'))
   elif loc.is_relative_to(w):actual.append(str(loc.relative_to(w)).removesuffix('.olean').replace('/','.'))
  assert sorted(actual)==sorted(pins['changes'][name]['direct']),(name,actual)
  run(sdk/'leanchecker',name,cwd=cwd,env=env|{'LEAN_PATH':str(u)} if pp else env)
  for ext,h in pins['changes'][name]['facets'].items():assert sha((reg/f.with_suffix(ext)).read_bytes())==h,(name,ext)
 gen=runpy.run_path(str(Q.parent/'replay.py'));fixture=w/'fixture';fixture.mkdir();original=gen['generate'](fixture);shutil.copyfile(original,w/'watched')
 for mode,profile,n in [('ordinary','plain','plain.bit'),('later','exit','later.exit')]:
  run(sdk/'lean','--run',Q.parent/'Counter.lean',mode,profile,w/'watched','x',w/n,env=env|{'LEAN_PATH':str(donor)})
 shutil.copyfile(B/'GenericMain.lean',w/'GenericMain.lean')
 with tarfile.open(B/'inputs.tar.xz') as t:(w/'glibc').write_bytes(t.extractfile('orig').read())
 run(sys.executable,'-B',Q/'contexts.py',w,sdk);assert (w/'contexts.json').read_bytes()==(Q/'contexts.json').read_bytes()
 (w/'only-reback').write_bytes(gzip.decompress(next(research.rglob('suite/61-cli-program-roles.elf.gz')).read_bytes()))
 for g in (donor,u):
  r=sp.run([sdk/'lean','--run',w/'Last.lean','--set-rpath','/x','--output',w/'last',w/'only-reback'],env=env|{'LEAN_PATH':str(g)},capture_output=True)
  assert r.returncode==1 and not r.stdout and r.stderr==b'patchelf: changed enrolled file bytes\n' and not (w/'last').exists()
print('Rebuilt the selector, verified its seven complete module bindings and kernels, and reproduced enrolled outcomes.')
