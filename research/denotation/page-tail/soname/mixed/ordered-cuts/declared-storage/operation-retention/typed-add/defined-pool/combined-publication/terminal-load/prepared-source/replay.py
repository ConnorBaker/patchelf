"""Rebuild both comparisons on the verified 7a42 flat VM and check their normal callers."""
from pathlib import Path
import sys,subprocess as sp,json,gzip,os,hashlib,shutil,tempfile,shlex,runpy
Q=Path(__file__).resolve().parent; repo,sdk,lib=map(lambda x:Path(x).resolve(),sys.argv[1:]); pins=json.load(gzip.open(Q/'bindings.json.gz'));B=Q.parents[2]
def sh(*a,**kw):return sp.run(list(map(str,a)),check=True,**kw)
def digest(b):return hashlib.sha256(b).hexdigest()
base=pins['base']; D=json.load(gzip.open(B/'original-resources/inputs.json.gz'))['modules']
for p in [B/'combined-publication/bindings.json',Q.parent/'bindings.json']:D.update(json.loads(p.read_text())['changed'])
for k,v in D.items():
 f=Path(*k.split('.'))
 for ext,h in v['facets'].items():assert digest((lib/f.with_suffix(ext)).read_bytes())==h,(k,ext)
 if k.startswith('Patchelf.'):assert digest(sp.check_output(['git','-C',repo,'show',f'{base}:lean/{f}.lean']))==v['source']
research=next(p for p in Q.parents if p.name=='research');E=next(research.rglob('strict-alternatives/case61-reback/realize.py')); fixture=E.parents[2]/'61-cli-program-roles.elf.gz';N=next(research.rglob('original-load-tail/native-frame.py'));R=next(research.rglob('strict-alternatives/request-residual/replay.py')).parent
with tempfile.TemporaryDirectory(prefix='prepared-source-') as w:
 t=Path(w);(t/'lib').symlink_to(lib,target_is_directory=True);shutil.copyfile(Q/'MainOnly.lean',t/'MainOnly.lean');(t/'version').write_bytes(sp.check_output(['git','-C',repo,'show',base+':version']))
 test=t/'61.sh';test.write_bytes(sp.check_output(['git','-C',repo,'show',base+':lean/tests/cases/61-cli-program-roles.sh']))
 sh(sys.executable,'-B',Q/'fixtures.py',t,E,fixture,test)
 for key,patch in [('upper','common'),('new','copy')]:
  src=t/(key+'-source')/'lean';reg=t/key;reg.mkdir();src.mkdir(parents=True)
  changes=pins['products'][key];done=set();env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(reg),'PYTHONDONTWRITEBYTECODE':'1'}
  for k,v in D.items():
   f=Path(*k.split('.'));p=src/f.with_suffix('.lean')
   if k in changes:
    p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(sp.check_output(['git','-C',repo,'show',f'{base}:lean/{f}.lean']))
   else:
    for ext in v['facets']:
     dest=reg/f.with_suffix(ext);dest.parent.mkdir(parents=True,exist_ok=True);dest.symlink_to(lib/f.with_suffix(ext))
  (src.parent/'version').write_bytes((t/'version').read_bytes());sh('patch','-p1','-i',Q/(patch+'.patch'),cwd=src.parent,stdout=sp.DEVNULL)
  while rest:=changes.keys()-done:
   k=next(k for k in sorted(rest) if not rest.intersection(changes[k]['direct']));f=Path(*k.split('.'));p=src/f.with_suffix('.lean');d=reg/f.with_suffix('.olean');d.parent.mkdir(parents=True,exist_ok=True)
   assert digest(p.read_bytes())==changes[k]['source']
   sh(sdk/'lean','-DwarningAsError=true','-o',d,f.with_suffix('.lean'),cwd=src,env=env)
   deps=sp.check_output([sdk/'lean','--deps',f.with_suffix('.lean')],cwd=src,env=env,text=True).splitlines()
   assert sorted(str(Path(x).relative_to(reg)).removesuffix('.olean').replace('/','.') for x in deps if x.startswith(str(reg)+'/'))==sorted(changes[k]['direct'])
   sh(sdk/'leanchecker',k,cwd=src,env=env)
   for ext,h in changes[k]['facets'].items():assert digest((reg/f.with_suffix(ext)).read_bytes())==h,(k,ext)
   done.add(k)
  sh(sys.executable,'-B',Q/'commands.py',t,sdk,key,'none.src','moved.src','generic.src','missaddr.src')
  if key=='upper':
   result=sp.check_output([sdk/'lean','--run',Q/'Probe.lean',t],env=env)
   assert result==(Q/'probe.txt').read_bytes()
   assert json.loads((t/'upper-effects.json').read_text())==json.loads((Q/'control-baseline.json').read_text())
  else:
   proof=t/'Preparation.lean';shutil.copyfile(Q/'Preparation.lean',proof);sh(sdk/'lean','-DwarningAsError=true','-o',t/'Preparation.olean',proof.name,cwd=t,env=env);sh(sdk/'leanchecker','Preparation',cwd=t,env=env|{'LEAN_PATH':str(t)+':'+str(reg)})
   sh(sys.executable,'-B',Q/'live.py',t,E,N,test);assert (t/'live.json').read_bytes()==(Q/'live.json').read_bytes()
   sh(sys.executable,'-B',Q/'commands.py',t,sdk,key,'cross.src');assert json.loads((t/'new-effects.json').read_text())==json.loads((Q/'copy-effects.json').read_text())
   exe=t/'editor';exe.write_text('#!/bin/sh\nexec '+shlex.join(['env','LEAN_PATH='+str(reg),str(sdk/'lean'),'--run',str(t/'MainOnly.lean')])+' "$@"\n');exe.chmod(0o700)
   result=sp.check_output([sys.executable,'-B',R/'replay.py',exe]);assert digest(result)==pins['evidence']['36-command-residual']
   sh(sys.executable,'-B',Q/'packages.py',t,sdk,B,R,key);assert json.loads((t/'new-packages.json').read_text())==pins['evidence']['aliased-counted-and-4-installed']
print('Both source-bound comparisons, kernel checks, paired commands, native readers and registered controls passed.')
