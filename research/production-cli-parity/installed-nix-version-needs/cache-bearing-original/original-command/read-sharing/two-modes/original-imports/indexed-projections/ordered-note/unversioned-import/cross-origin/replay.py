"""Replay seven selected leaves against a frozen source-identical old parent library."""
import argparse, gzip, hashlib, json, os, pathlib, subprocess, tempfile
P=pathlib.Path
here=P(__file__).resolve().parent
a=argparse.ArgumentParser()
for key in ['repo','sdk','fixture']:a.add_argument('--'+key,type=P,required=True)
a.add_argument('--lib',type=P,action='append',required=True)
a=a.parse_args()
parent=json.load(gzip.open(here/'parent.json.gz'))
fresh=json.loads((here/'fresh.json').read_text())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(args,**kw):return subprocess.run(args,check=True,**kw)
assert sha(a.fixture)=='427920e1e8715921838218634e6cc5ad72d67b2af5e9e6962211f3b3c21b29a7'
env=os.environ|{'PATH':str(a.sdk.resolve())+':'+os.environ['PATH']}
base=os.pathsep.join(str(p.resolve()) for p in a.lib)
mods=['CrossNames','CrossSymbolSource','CrossRole','CrossRoleList','CrossWorlds','CrossSemantics','CrossAcquire']
with tempfile.TemporaryDirectory() as wd:
 w=P(wd); old=w/'old'; sel=w/'selected'; add=w/'additive'
 for d in [old,sel,add]:d.mkdir()
 for k,r in parent.items():
  rel=P(*k.split('.'))
  o=next(p/rel.with_suffix('.olean') for p in a.lib if (p/rel.with_suffix('.olean')).is_file()); assert sha(o)==r['olean'],k
  b=subprocess.check_output(['git','-C',a.repo,'cat-file','blob',r['blob']])
  assert hashlib.sha256(b).hexdigest()==r['source'],k
  for n,h in r['direct'].items():assert parent[n]['olean']==h,(k,n)
  if k in mods:(old/(k+'.lean')).write_bytes(b)
 def check(d,libs,module):
  run(['lean','-DwarningAsError=true','-o',module+'.olean',module+'.lean'],cwd=d,env=env|{'LEAN_PATH':libs})
  assert sha(d/(module+'.olean'))==fresh[module],module
 def test(d,libs,name,log):
  out=subprocess.check_output(['lean','--run',str(here/name),str(a.fixture.resolve())],cwd=d,env=env|{'LEAN_PATH':libs})
  assert out==(here/log).read_bytes(),name
 test(old,base,'Probe.lean','before.log')
 libs=str(sel)+':'+base
 for k in mods:
  n=k+'.lean'
  (sel/n).write_bytes((here/n if k=='CrossNames' else old/n).read_bytes())
  check(sel,libs,k)
 run(['leanchecker','CrossAcquire'],cwd=sel,env=env|{'LEAN_PATH':libs})
 test(sel,libs,'Probe.lean','actual.log')
 test(sel,libs,'Controls.lean','controls.log')
 run(['python3',str(here/'generate.py'),old,here/'CrossNames.lean',add/'CrossCompatible.lean'])
 assert sha(add/'CrossCompatible.lean')==sha(here/'CrossCompatible.lean')
 libs=str(add)+':'+base
 check(add,libs,'CrossCompatible')
 run(['leanchecker','CrossCompatible'],cwd=add,env=env|{'LEAN_PATH':libs})
 test(add,libs,'Witness.lean','witness.log')
print('113 parent module identities, seven selection artifacts and one additive witness reproduced')
