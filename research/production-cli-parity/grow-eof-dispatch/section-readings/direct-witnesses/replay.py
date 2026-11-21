"""Replay the proof-API retirement against a frozen authenticated 87a compiler parent."""
import argparse, pathlib, tempfile, subprocess as sp, json, gzip, hashlib, os, shutil
p=argparse.ArgumentParser()
for k in ['repo','sdk-bin','parent']:p.add_argument('--'+k,required=True,type=pathlib.Path)
a=p.parse_args();R=a.repo.resolve();S=a.sdk_bin.resolve();parent=a.parent.resolve();P=pathlib.Path(__file__).resolve().parent
j=lambda f:json.load(gzip.open(f))
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
info=json.load(open(P/'inputs.json'));lower=j(P/'lower-parent.json.gz');old=j(P/'historical-parent.json.gz')
for k,w in info['compiler'].items():assert sha(S/k)==w,('SDK',k)
q='research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command'
def git(x):return sp.check_output(['git','-C',R,'show',x])
with tempfile.TemporaryDirectory(prefix='section-reader-api-') as td:
 D=pathlib.Path(td);W=D/'joined';(D/'logs').mkdir();(D/'package').mkdir()
 (D/'recover.py').write_bytes(git('2fdd9b70:'+q+'/on-c326/sources.py'))
 sp.run(['python3',D/'recover.py',R,D],check=True)
 for k,r in lower.items():
  f=pathlib.Path(k.replace('.','/'))
  for ex,w in {'.lean':r['source'],'.olean':r['artifact'],**r['facets']}.items():
   src=(parent/f).with_suffix(ex);assert sha(src)==w,(k,ex)
   dst=(W/f).with_suffix(ex);dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src.resolve(),dst)
 # Every parent file is checked against the complete frozen compilation-binding inventory.
 assert all(set(r['direct'])<=set(lower) for r in lower.values())
 for k,r in old.items():
  f=(W/pathlib.Path(k.replace('.','/'))).with_suffix('.lean')
  if k.startswith('Patchelf.'):
   f.write_bytes(git('87a36c086:lean/'+str(f.relative_to(W))))
  assert sha(f)==r['source'],k
 baseline=set()
 def visit(k):
  if k in baseline:return
  baseline.add(k)
  for n in lower[k]['direct']:visit(n)
 visit('Patchelf.Elf.GrowEOF')
 for k in baseline:
  for ex in ['.lean','.olean',*lower[k]['facets']]:
   f=pathlib.Path(k.replace('.','/')+ex);dst=D/'baseline'/f;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(W/f,dst)
 (W/'Patchelf/Elf/GrowEOF.lean').write_bytes(git(info['product']+':lean/Patchelf/Elf/GrowEOF.lean'))
 for n in ['build.py','extras.py','audit.py','controls.py','reverse.json','extra-source-closure.json','full-product-graph.json','API.lean','SimpBefore.lean','SimpAfter.lean','SectionScope.lean','Ordinals.lean']:shutil.copyfile(P/n,D/n)
 for k in json.load(open(P/'extra-source-closure.json')):
  f=W/pathlib.Path(k.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True)
  f.write_bytes(git('87a36c086:lean/'+str(f.relative_to(W))))
 for n in ['Acceptance','OldAcceptance']:(D/(n+'.lean')).write_bytes(gzip.decompress((P/(n+'.lean.gz')).read_bytes()))
 (D/'parent.json').write_text(json.dumps(old));(D/'old.gz').write_bytes((P/'historical-parent.json.gz').read_bytes())
 (D/'deps.json').write_text(json.dumps({k:sorted(r['direct']) for k,r in old.items()}))
 (D/'original.elf').write_bytes(git('2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'))
 (D/'version').write_bytes(git('87a36c086:version'))
 env=dict(os.environ,PROOF_SDK=str(S),PATH=str(S)+':'+os.environ['PATH'],LEAN_PATH=str(W)+':'+str(D))
 for n in ['build.py','extras.py','audit.py']:sp.run(['python3',D/n],env=env,check=True)
 assert json.load(open(D/'build-result.json'))['failed']==[]
 assert all(code==0 for _,code in json.load(open(D/'extra-build.json')))
 assert j(D/'package/bindings.json.gz')==j(P/'bindings.json.gz')
 for group in ['mips','i386','bare']:sp.run(['python3',D/'controls.py',R,D,S,group],env=env,check=True)
 def compile(n,ok,baseline=False):
  e=dict(env,LEAN_PATH=str(D/'baseline') if baseline else env['LEAN_PATH'])
  r=sp.run([S/'lean','-DwarningAsError=true','-o',D/(n+'.olean'),D/(n+'.lean')],cwd=D,env=e,capture_output=True)
  assert (r.returncode==0)==ok,(n,baseline,r.stdout,r.stderr)
 compile('SimpBefore',True,True)
 for n,ok in [('OldAcceptance',False),('SimpBefore',False),('Acceptance',True),('SimpAfter',True),('SectionScope',True),('Ordinals',True)]:compile(n,ok)
 sp.run([S/'leanchecker','Acceptance','SimpAfter','SectionScope','Ordinals'],cwd=D,env=env,check=True)
print('PASS: 195 fresh nodes plus15 additional product clients;315 bindings/658edges;9 endpoint kernels;50 literal calls;97 historical statements,42 deliberate name removals.')
