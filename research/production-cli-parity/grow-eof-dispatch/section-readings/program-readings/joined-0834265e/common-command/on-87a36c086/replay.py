"""Freshly recompile the historical170 against the exact authenticated87a direct compiler tier."""
import argparse,pathlib,tempfile,subprocess as sp,sys,gzip,json,hashlib,os,shutil
p=argparse.ArgumentParser()
for k in ['repo','sdk-bin','flat']:p.add_argument('--'+k,required=True,type=pathlib.Path)
a=p.parse_args();here=pathlib.Path(__file__).resolve().parent;repo=a.repo.resolve();sdk=a.sdk_bin.resolve();flat=a.flat.resolve()
q='research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command'
def git(x):return sp.check_output(['git','-C',repo,'show',x])
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
expected=json.load(gzip.open(here/'bindings.json.gz'));external={k for k in expected if not k.startswith(('Patchelf.','Cli.'))};assert len(external)==170
with tempfile.TemporaryDirectory(prefix='public87a-replay-') as td:
 d=pathlib.Path(td);(d/'logs').mkdir();(d/'package').mkdir()
 (d/'recover.py').write_bytes(git('2fdd9b70:'+q+'/on-c326/sources.py'));sp.run([sys.executable,d/'recover.py',repo,d],check=True)
 (d/'old.gz').write_bytes(git('34c151fe4:'+q+'/on-4f4160d1/bindings.json.gz'))
 (d/'original.elf').write_bytes(git('2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'))
 lower={k:r for k,r in expected.items() if k not in external}
 for k,r in lower.items():
  f=pathlib.Path(k.replace('.','/'))
  for ex in ['.lean','.olean',*r['facets']]:
   src=(flat/f).with_suffix(ex);dst=(d/'joined'/f).with_suffix(ex);dst.parent.mkdir(parents=True,exist_ok=True)
   want=r['source'] if ex=='.lean' else r['artifact'] if ex=='.olean' else r['facets'][ex]
   assert sha(src)==want,(k,ex)
   try:os.link(src.resolve(),dst)
   except OSError:shutil.copyfile(src,dst)
 (d/'lower.json').write_text(json.dumps(lower));(d/'deps.json').write_text(json.dumps({k:sorted(r['direct']) for k,r in expected.items()}))
 env=dict(os.environ,PROOF_SDK=str(sdk))
 for f in ['rebuild.py','audit.py']:
  (d/f).write_bytes((here/f).read_bytes());sp.run([sys.executable,d/f],env=env,check=True)
 assert json.load(open(d/'build-result.json'))=={'failed':[],'blocked':[]}
 assert json.load(gzip.open(d/'package/bindings.json.gz'))==expected
 for k in ['mips','i386','bare']:sp.run([sys.executable,d/'previous/controls.py',repo,d,sdk,k],check=True)
 (d/'joined/CacheDefault.lean').write_bytes((d/'previous/CacheDefault.lean').read_bytes())
 proofenv=dict(env,LEAN_PATH=str(d/'joined'),PATH=str(sdk)+':'+os.environ['PATH'])
 sp.run([sdk/'lean','-DwarningAsError=true','-o','CacheDefault.olean','CacheDefault.lean'],cwd=d/'joined',env=proofenv,check=True)
 sp.run([sdk/'leanchecker','CacheDefault'],cwd=d/'joined',env=proofenv,check=True)
print('PASS:170 original research sources freshly rebuilt,315 full bindings,9 public kernels+cache equation,50 literal invocations.')
