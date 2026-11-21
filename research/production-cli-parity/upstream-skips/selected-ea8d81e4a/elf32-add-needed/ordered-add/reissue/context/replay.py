"""Rebuild the verified reissue caller against its authenticated 132155ba compiled parent."""
import argparse,gzip,hashlib,io,json,os,shutil,subprocess as sp,sys,tarfile,tempfile
from pathlib import Path
a=argparse.ArgumentParser(description=__doc__)
a.add_argument('lower',type=Path,help='direct Lean 132155bae normal source/facet prefix')
a.add_argument('sdk',type=Path,help='Lean 4.29.1 bin')
a.add_argument('--resident',action='store_true',help='replay the smaller compiled-base public realization')
a.add_argument('--guest',nargs=3,type=Path,metavar=('QEMU','LD','LIBC'))
args=a.parse_args();here=Path(__file__).resolve().parent;lower=args.lower.resolve();sdk=args.sdk.resolve()
context=here
if args.resident:here=here.parent/'resident'
repo=sp.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip()
read=lambda ref:sp.check_output(['git','-C',repo,'show',ref])
sha=lambda b:hashlib.sha256(b).hexdigest()
def packed(p):return json.loads(gzip.decompress(p.read_bytes()))
def run(argv,wd,env):return sp.check_output(argv,cwd=wd,env=env,stderr=sp.STDOUT)
q=here.parent.parent
pin='a76f3d4045c9b2668a6427b62ef2410a8dcad429:'
base='132155bae9b1a7989ca2d49904f66ba645e25bed'
batch=pin+q.relative_to(repo).as_posix()+'/registered-batch/'
expected=packed(here/'bindings.json.gz')
baseline=json.loads(gzip.decompress(read(batch+'main.gz')))
routes=json.loads(read(batch+'sources.json'))
with tempfile.TemporaryDirectory(prefix='reissue-cases-') as td:
 w=Path(td); normal=w/'product'; proofs=w/'research';data=w/'data'
 for p in [normal,proofs,data]:p.mkdir()
 (w/'version').write_bytes(read(base+':version'))
 patch=(here/'product.patch').read_bytes()
 for n,r in baseline.items():
  f=Path(*n.split('.'));(normal/f).parent.mkdir(exist_ok=True,parents=True)
  for e,h in {'.lean':r['source'],**r['facets']}.items():
   src=lower/f.with_suffix(e);dest=normal/f.with_suffix(e)
   assert sha(src.read_bytes())==h,(n,e)
   shutil.copyfile(src,dest)
 # Embed only the proposed product changes; the Git parent supplies their context.
 sp.run(['patch','--silent','-p2'],input=patch,cwd=normal,check=True)
 sf=w/'sources.py';sf.write_bytes(read('2fdd9b709:research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-c326/sources.py'))
 sp.run([sys.executable,sf,repo,w],check=True)
 env=os.environ|{'PATH':str(sdk)+os.pathsep+os.environ['PATH'],'LEAN_PATH':str(proofs)+os.pathsep+str(normal)}
 done=set()
 def build(n):
  if n in done:return
  r=expected[n]
  for k in r['direct']:build(k)
  f=Path(*n.split('.'));d=normal if n in baseline else proofs;src=d/f.with_suffix('.lean')
  if not src.exists():
   if (here/src.name).exists():src.write_bytes((here/src.name).read_bytes())
   elif n in routes:src.write_bytes(read(routes[n]))
   elif (q/'registered-batch'/src.name).exists():src.write_bytes(read(batch+src.name))
   else:src.write_bytes((w/'joined'/src.name).read_bytes())
  assert sha(src.read_bytes())==r['source'],n
  if n not in baseline or baseline[n]!=r:
   for e in r['facets']:(d/f.with_suffix(e)).unlink(missing_ok=True)
   run([sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f.with_suffix('.lean')],d,env)
  for e,h in r['facets'].items():assert sha((d/f.with_suffix(e)).read_bytes())==h,(n,e)
  done.add(n)
 for n in ['Patchelf.Main','ReissuePublic']:build(n);run([sdk/'leanchecker',n],w,env)
 roster=w/'roster.py';roster.write_bytes(read(pin+q.relative_to(repo).as_posix()+'/original/roster.py'))
 run([sys.executable,roster,sdk,w/'actual.gz','Patchelf.Main','ReissuePublic'],w,env)
 assert packed(w/'actual.gz')==expected
 for n in ['ordinary','large','libfoo.so','libbar.so']:
  with tarfile.open(q.parent/'fixtures.tar.gz') as t:(data/n).write_bytes(t.extractfile('lld/'+n).read())
 for n in ['add-needed-anchor','add-needed-anchor-stripped']:
  (data/n).write_bytes(gzip.decompress(read('5fe0a594a2e6322f00c12fc67972ce1f726b1345:lean/tests/fixtures/'+n+'.elf.gz')))
 oldenv=env|{'LEAN_PATH':str(lower)}
 run([sdk/'lean',here.parent/'historical/First.lean'],w,oldenv)
 if args.resident:
  for script,receipt in [('More','series.log'),('QualifiedSeries','qualified-series.log')]:
   assert run([sdk/'lean',here/(script+'.lean')],w,env)==(here/receipt).read_bytes(),script
  # Generate the three unregistered source variants using their original no-anchor construction.
  run([sdk/'lean',context/'Unregistered.lean'],w,env)
  run([sys.executable,context/'split.py'],w,env)
  assert run([sdk/'lean',here/'Controls.lean'],w,env)==(here/'minimum-controls.log').read_bytes()
  assert run([sdk/'lean',here/'Foreign.lean'],w,env)==(here/'foreign-proof.log').read_bytes()
  if args.guest:
   result=run([sys.executable,here/'series-guest.py',data,w/'series',*[p.resolve() for p in args.guest]],w,env)
   assert json.loads(result)==json.loads((here/'min-guest.json').read_bytes())
 else:
  for script,receipt in [('Second','proj-second.log'),('Third','proj-third.log'),('Unregistered','frozen-unreg.log'),('ProofCase','final-proof.log')]:
   file=here/(script+'.lean')
   if not file.exists():file=here.parent/'historical'/file.name
   result=run([sdk/'lean',file],w,env)
   assert result==(here/receipt).read_bytes(),(script,result)
  for n in ['ordinary','add-needed-anchor','add-needed-anchor-stripped']:assert (data/(n+'.unregistered.second')).read_bytes()==b'SENTINEL'
  run([sys.executable,here/'split.py'],w,env);assert run([sdk/'lean',here/'Bound.lean'],w,env)==(here/'bound.log').read_bytes()
  shutil.copyfile(here/'Coverage.lean',w/'Coverage.lean');run([sdk/'lean','-o','Coverage.olean','Coverage.lean'],w,env)
  run([sdk/'leanchecker','Coverage'],w,env|{'LEAN_PATH':str(w)+os.pathsep+env['LEAN_PATH']})
  if args.guest:
   observed=run([sys.executable,here/'third-guest.py',data,*[p.resolve() for p in args.guest]],w,env)
   assert json.loads(observed)==json.loads((here/'three-guest.json').read_bytes())
 print('PASS all sources/facets/dependencies, certified bytes, selected kernels, actual compound origins, bounds and refusals.')
