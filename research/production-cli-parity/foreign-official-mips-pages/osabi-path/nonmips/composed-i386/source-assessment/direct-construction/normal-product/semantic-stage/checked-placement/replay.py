"""Verify the checked dependency cut, optionally rebuilding it from a compiled f664 parent."""
import argparse, concurrent.futures, gzip, hashlib, json, os, shutil, subprocess, tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
for opt in ['sdk','repo']: p.add_argument('--'+opt,type=Path,required=True)
source = p.add_mutually_exclusive_group(required=True)
source.add_argument('--parent',type=Path,help='source-bound f664 product and GroupedConstruction proof modules in a single prefix')
source.add_argument('--checked',type=Path,help='verify the already rebuilt 686ffa40d product and proof modules in place')
p.add_argument('--cases',action='store_true')
args=p.parse_args()
sdk=args.sdk.resolve();repo=args.repo.resolve()
old=json.loads(gzip.decompress((here.parent/'bindings.json.gz').read_bytes()))
new=json.loads(gzip.decompress((here/'checked-bindings.json.gz').read_bytes()))
product='686ffa40d2ac907c0d7e12189f8f2a612f757216'
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def stem(n): return Path(*n.split('.'))
def git(key):return subprocess.check_output(['git','-C',repo,'show',key])
def call(cmd,root,env):subprocess.run(cmd,cwd=root,env=env,check=True)
def verify_module(n,rows,root):
 s=stem(n);row=rows[n]
 for ext,key in [('.lean','source'),('.olean','artifact')]:
  assert sha((root/s).with_suffix(ext))==row[key],(n,key)

with tempfile.TemporaryDirectory(prefix='checked-placement-') as tmp:
 work=Path(tmp);root=args.checked.resolve() if args.checked else work/'lean'
 env=dict(os.environ,LEAN_PATH=str(root),PATH=str(sdk)+':'+os.environ['PATH'])
 if args.parent:
  parent=args.parent.resolve();root.mkdir()
  for n,row in old.items():
   verify_module(n,old,parent)
   s=stem(n);(root/s.parent).mkdir(parents=True,exist_ok=True)
   for ext in ('.lean','.olean','.olean.private','.olean.server','.ir'):
    src=(parent/s).with_suffix(ext)
    if src.exists():shutil.copyfile(src,(root/s).with_suffix(ext))
  (work/'version').write_bytes(git(product+':version'))
  for n,row in new.items():
   if n.startswith('Patchelf.') and (n not in old or old[n]['source']!=row['source']):
    s=stem(n).with_suffix('.lean');(root/s).write_bytes(git(product+':lean/'+str(s)))
  call(['patch','-p1','-i',here/'upper.patch'],root,env)
  todo={n for n in new if n not in old or old[n]['source']!=new[n]['source']}
  while any(n not in todo and todo.intersection(row['direct']) for n,row in new.items()):
   todo.update(n for n,row in new.items() if todo.intersection(row['direct']))
  assert len(todo)==133
  def compile_one(n):
   s=stem(n);call([sdk/'lean','-DwarningAsError=true','-o',s.with_suffix('.olean'),s.with_suffix('.lean')],root,env)
   verify_module(n,new,root)
  with concurrent.futures.ThreadPoolExecutor(4) as pool:
   while todo:
    batch=[n for n in sorted(todo) if not todo.intersection(new[n]['direct'])]
    assert batch;list(pool.map(compile_one,batch));todo.difference_update(batch)
 def audit(n):
  verify_module(n,new,root)
  out=subprocess.check_output([sdk/'lean','--deps',stem(n).with_suffix('.lean')],cwd=root,env=env,text=True)
  deps={'.'.join(q.relative_to(root).with_suffix('').parts):sha(q) for line in out.splitlines() if (q:=Path(line)).is_relative_to(root)}
  assert deps==new[n]['direct'],n
 with concurrent.futures.ThreadPoolExecutor(4) as pool:list(pool.map(audit,new))
 for n in ('Patchelf.Main','GroupedConstruction'):call([sdk/'leanchecker',n],root,env)
 print('Verified 194 modules, 420 import bindings and both kernel roots.',flush=True)
 if args.cases:
  fixture=work/'original';fixture.write_bytes(git('2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'))
  log=work/'cases.json'
  call(['python3',here/'cases.py','--sdk',sdk,'--lib',root,'--source',fixture,'--log',log],root,env)
  assert log.read_bytes()==(here/'cases.json').read_bytes()
