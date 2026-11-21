"""Rebuild the 30 actual project dependencies or verify a supplied fixed lower, then check all proof leaves."""
from pathlib import Path
import argparse,hashlib,json,os,shutil,subprocess as sp,sys,tempfile
from ledger import ledger
p=argparse.ArgumentParser()
for x in ('repo','sdk','editor'):p.add_argument('--'+x,type=Path,required=True)
p.add_argument('--lower',type=Path)
a=p.parse_args();repo,sdk,editor=map(Path.resolve,(a.repo,a.sdk,a.editor));here=Path(__file__).resolve().parent
E=json.loads((here/'final.json').read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(editor)=='24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768'
def blob(pin,path):return sp.check_output(['git','-C',repo,'show',f'{pin}:{path}'])
with tempfile.TemporaryDirectory(prefix='wire-package-') as t:
 t=Path(t);w=t/'work';w.mkdir();l=a.lower.resolve() if a.lower else t/'product';l.mkdir(exist_ok=True)
 env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(w)+':'+str(l),'PYTHONDONTWRITEBYTECODE':'1'}
 def run(args,cwd=w,**opts):return sp.run(args,cwd=cwd,env=env,check=True,**opts)
 done=set()
 def product(n):
  if n in done:return
  r=E[n];rel=Path(*n.split('.')).with_suffix('.lean')
  for i in r['deps']:product(i)
  if not a.lower:
   src=l/rel;src.parent.mkdir(parents=True,exist_ok=True);src.write_bytes(blob('027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6','lean/'+str(rel)))
   cmd=[sdk/'lean','-DwarningAsError=true']
   setup=dict(name=n,package='patchelf',isModule=True,importArts={},dynlibs=[],plugins=[],options={})
   (l/'setup.json').write_text(json.dumps(setup))
   for options in (['--setup','setup.json'],[]):
    run(cmd+options+['-o',rel.with_suffix('.olean'),rel],l)
    if sha(src.with_suffix('.olean'))==r['olean']:break
  assert sha(l/rel)==r['source'] and sha((l/rel).with_suffix('.olean'))==r['olean'],n
  done.add(n)
 for n in E:
  if n.startswith('Patchelf.'):product(n)
 parent='research/production-cli-parity/dual-path-provider'
 for n in ('Selected','Runtime','Qualify'):
  sub='normalize/selector' if n=='Selected' else 'package-contract/retag'
  (w/(n+'.lean')).write_bytes(blob('2be342edb',f'{parent}/{sub}/{n}.lean'))
 for n in ('Election','Decode','SourceAction','Package','Apply'):
  (w/(n+'.lean')).write_bytes(blob('83a98b768',f'{parent}/package-contract/all-runpaths/{n}.lean'))
 for n in ('FiniteTyped','WireValidation'):
  (w/(n+'.lean')).write_bytes(blob('1ca39d78f',f'research/lean-api-audits/ordered-edit-observation/retag/empty-support/{n}.lean'))
 for f in here.glob('*.lean'):shutil.copyfile(f,w/f.name)
 run([sys.executable,here/'prepare.py',repo])
 for n in ['Selected','Runtime','Qualify','Election','Decode','SourceAction','Package','Core','ShapeUpdate',
           'NativeHeaderFrame','SectionFrame','RowsCongruent','DecodedFrame','FiniteTyped','WireValidation',
           'Local','MultiValid','SectionRights','Certified']:
  assert sha(w/(n+'.lean'))==E[n]['source'],n
  run([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'])
 run([sdk/'leanchecker','Certified'])
 assert ledger(w,l,sdk)==E
 files=t/'cases';files.mkdir()
 cases=run([sys.executable,here/'cases.py',sdk,editor,repo/parent,w,files],capture_output=True)
 assert json.loads(cases.stdout)==json.load(open(here/'results.json'))
 guest=run([sys.executable,here.parent/'guest.py','--editor',editor,'--helpers',repo/parent,'--lean',sdk/'lean','--runner',w/'Run.lean'],capture_output=True)
 assert json.loads(guest.stdout)==json.load(open(here/'guest.json'))
print('PASS source bindings, kernel, eight original qualifications and moved Bash package')
