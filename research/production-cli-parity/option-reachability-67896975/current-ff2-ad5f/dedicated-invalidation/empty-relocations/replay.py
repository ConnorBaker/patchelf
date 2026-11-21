"""Rebuild the changed reverse and audit the existing b61 donor before using it."""
import argparse,gzip,hashlib,json,os,shutil,subprocess,sys,tempfile
from pathlib import Path
ap=argparse.ArgumentParser()
for key in ['repo','baseline','sdk','reference']: ap.add_argument('--'+key,type=Path,required=True)
a=ap.parse_args();repo,base,sdk,ref=map(Path.resolve,[a.repo,a.baseline,a.sdk,a.reference])
here=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def git(name):return subprocess.check_output(['git','-C',repo,'show',name])
def run(*args,**kw):return subprocess.run(args,check=True,**kw)
parent='217fe892a:research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-b61d/bindings.json.gz'
product='c326f2bad8e2cdefff446e7c8ed096d463d9a195'
fixture='471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz'
assert sha(ref.read_bytes())=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
expected=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
with tempfile.TemporaryDirectory() as work:
 w=Path(work); lower=w/'parent.json.gz';lower.write_bytes(git(parent));old=json.loads(gzip.decompress(lower.read_bytes()))
 (w/'version').write_bytes(git(product+':version'))
 target=w/'lean';target.mkdir()
 for n in expected:
  f=Path(*n.split('.'));row=old[n]
  for ext,digest in {'.lean':row['source'],'.olean':row['artifact'],**row['facets']}.items():
   src=base/f.with_suffix(ext); dst=target/f.with_suffix(ext)
   assert sha(src.read_bytes())==digest,(n,ext);dst.parent.mkdir(parents=True,exist_ok=True)
   try:os.link(src.resolve(strict=True),dst)
   except OSError:shutil.copyfile(src,dst)
 f=Path('Patchelf/Elf/ClassCacheInvalidation.lean');(target/f).unlink();(target/f).write_bytes(git(product+':lean/'+str(f)))
 run(sys.executable,here/'rebuild.py',target,sdk,lower)
 run(sys.executable,here/'verify.py',target,lower,sdk,w/'bindings.json.gz')
 assert json.loads(gzip.decompress((w/'bindings.json.gz').read_bytes()))==expected
 env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[w,target])),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
 for n in ('Row','Staged'):
  shutil.copyfile(here/(n+'.lean'),w/(n+'.lean'))
  run(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean',cwd=w,env=env)
 run(sdk/'leanchecker','Staged',cwd=w,env=env)
 (w/'source.so').write_bytes(gzip.decompress(git(fixture)))
 run(ref,'--build-resolution-cache','--output',w/'cache.so',w/'source.so')
 run(sys.executable,here/'controls.py','--source',w/'cache.so','--base',base,'--candidate',target,'--sdk',sdk,'--reference',ref,'--out',w/'grid')
 assert (w/'grid/results.json').read_bytes()==(here/'results.json').read_bytes()
 run(sdk/'lean','--run',here/'Check.lean',w/'grid/empty-rel.so',w/'grid/one-rel.so',cwd=w,env=env)
