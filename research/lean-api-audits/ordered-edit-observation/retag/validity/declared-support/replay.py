"""Recompile the public theorem with declared section support and replay the saved originals."""
import argparse,json,os,sys,subprocess,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
def main():
 p=argparse.ArgumentParser(description=__doc__)
 for k in ('repo','sdk','new','old','native','previous'):
  p.add_argument('--'+k,type=Path,required=True)
 p.add_argument('--cli',type=Path,help='Separate Lake Cli library for the new lower')
 p.add_argument('--bash',type=Path);p.add_argument('--cpp',type=Path)
 a=p.parse_args(); assert bool(a.bash)==bool(a.cpp)
 repo,sdk,new,old,native,previous=map(Path.resolve,(a.repo,a.sdk,a.new,a.old,a.native,a.previous))
 with tempfile.TemporaryDirectory(prefix='retag-declared-') as tmp:
  w=Path(tmp);env=os.environ|{'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
  def run(args,e=env,cwd=w):return subprocess.check_output(args,cwd=cwd,env=e,text=True)
  def py(name,*args,e=env):return run([sys.executable,here/name,*args],e)
  lower=new
  ne=env|{'EXTRA_LEAN_PATH':str(a.cli.resolve()) if a.cli else ''}
  for name,path,environ in [('old',old,env),('new',new,ne)]:
   print(py('prepare.py',repo,sdk,w/name,path,name,e=environ),end='')
  ne|={'LEAN_PATH':os.pathsep.join(map(str,[w/'new',new]))+os.pathsep+ne['EXTRA_LEAN_PATH']}
  audit=json.loads(py('audit.py',w/'new',sdk,new,e=ne));assert audit==json.load(open(here/'bindings.json'))
  (w/'Necessary.lean').write_bytes((here/'Necessary.lean').read_bytes())
  run([sdk/'lean','-DwarningAsError=true','-o','Necessary.olean','Necessary.lean'],ne)
  run([sdk/'leanchecker','Necessary'],ne|{'LEAN_PATH':str(w)+os.pathsep+ne['LEAN_PATH']})
  ins=w/'inputs';assert json.loads(py('native.py',repo,ins,native,previous))==json.load(open(here/'native.json'))
  oe=env|{'LEAN_PATH':str(w/'old')+os.pathsep+str(old)};v=here.parent
  out=''
  for k in ('clean','tail-byte','tail-empty'):
   out+=k+'\n'+run([sdk/'lean','--run',v/'Controls.lean',k,'old'],oe,ins)
   out+=run([sdk/'lean','--run',v.parent/'Cases.lean',k,k+'.cert','old'],oe,ins)
  assert out==(here/'old-cases.log').read_text()
  result=run([sdk/'lean','--run',here/'DeclaredCases.lean','clean','tail-empty','tail-byte','just-after'],ne,ins)
  result+=run([sdk/'lean','--run',v/'Controls.lean','clean','old'],ne,ins)
  result+=run([sdk/'lean','--run',v.parent/'Cases.lean','clean','actual','old'],ne,ins)
  assert result==(here/'positive.log').read_text()
  if a.bash:
   assert json.loads(py('nix.py',repo,ins,a.bash.resolve(),a.cpp.resolve(),e=ne))==json.load(open(here/'nix.json'))
  print('PASS original counterqualification, final support, certified retag, earlier providers and native comparison')
if __name__=='__main__':main()
