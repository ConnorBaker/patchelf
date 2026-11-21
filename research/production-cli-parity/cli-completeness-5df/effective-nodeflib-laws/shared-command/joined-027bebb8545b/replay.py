"""Rebuild the historical four public families from an authenticated normal 027b import prefix."""
import argparse,gzip,hashlib,json,os,shutil,subprocess as sp,tarfile,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
PRODUCT='027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6'
def load(p):return json.load(gzip.open(p))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 for k in ['repo','sdk','lower']:ap.add_argument('--'+k,type=Path,required=True)
 ap.add_argument('--check-inputs',action='store_true');ap.add_argument('--native',type=Path)
 args=ap.parse_args();repo,sdk,donor=map(Path.resolve,[args.repo,args.sdk,args.lower])
 h=repo/'research/production-cli-parity/cli-completeness-5df/effective-nodeflib-laws/shared-command';old=h/'joined-912e9c71f';cee=h/'joined-ceeccc32'
 env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'PROOF_SDK':str(sdk),'PARITY_REPO':str(repo)}
 with tempfile.TemporaryDirectory(prefix='public027b-') as tmp:
  d=Path(tmp);lower=d/'lower';lower.mkdir();env['PREFIX_INPUT']=str(d/'public/original.elf')
  with tarfile.open(h/'joined-c5b5a9143/sources.tar.gz') as t:t.extractall(d,filter='data')
  roster=load(HERE/'lower.json.gz')
  for m,r in roster.items():
   p=Path(*m.split('.'))
   if m.startswith('Patchelf.'):
    assert sp.check_output(['git','-C',repo,'show',PRODUCT+':lean/'+str(p.with_suffix('.lean'))])==(donor/p.with_suffix('.lean')).read_bytes()
   assert all(roster[k]['facets']['.olean']==v for k,v in r['direct'].items())
   for ext,digest in {'.lean':r['source'],**r['facets']}.items():
    f=p.with_suffix(ext);source=(donor/f).resolve();assert sha(source)==digest
    target=lower/f;target.parent.mkdir(parents=True,exist_ok=True);target.unlink(missing_ok=True)
    try:os.link(source,target)
    except OSError:shutil.copyfile(source,target)
  shutil.copyfile(HERE/'lower.json.gz',d/'lower.json.gz')
  def run(argv,cwd=d,output=None,more={}):
   q=sp.run(argv,cwd=cwd,env=env|more,stdout=sp.PIPE,stderr=sp.STDOUT)
   if output:(d/output).write_bytes(q.stdout)
   if q.returncode:raise RuntimeError(q.stdout.decode(errors='replace'))
   return q.stdout
  run(['patch','--silent','-p1','-i',cee/'cache/source.patch'],d/'cache/joined')
  for f in HERE.glob('*.py'):
   if f.name!='replay.py':shutil.copyfile(f,d/f.name)
  run(['python3',d/'provider-sources.py',repo,sdk,lower,d/'lower.json.gz',d/'provider'])
  for family in ['public','cache','retry','provider']:
   w=d/family/('work' if family=='provider' else 'joined')
   for f in lower.rglob('*'):
    if f.is_file():
     target=w/f.relative_to(lower);target.parent.mkdir(parents=True,exist_ok=True);target.unlink(missing_ok=True);os.link(f,target)
   for m,r in load(old/family/'bindings.json.gz').items():
    if m not in roster:assert sha(w/Path(*m.split('.')).with_suffix('.lean'))==r['source']
  shutil.copyfile(cee/'OriginalDSO.lean',d/'provider/work/OriginalDSO.lean')
  if args.check_inputs:print('Verified159 normal source/facet sets and unchanged four-family research sources.');return
  run(['python3',d/'build-four.py'],output='build-four.log')
  for family,name in [('public','CacheDefault'),('provider','OriginalDSO')]:
   w=d/family/('work' if family=='provider' else 'joined')
   run([sdk/'lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],w,more={'LEAN_PATH':str(w)})
  run(['python3',d/'audit-four.py'],output='audit-four.log')
  run(['python3',d/'cache-controls.py',repo,d,sdk],output='cache-controls.log')
  run(['python3',d/'public-controls.py',repo,d,sdk],output='public-controls.log')
  q=d/'retry'
  with tarfile.open(q/'inputs.tar.gz') as t:t.extractall(q,filter='data')
  shutil.copyfile(q/'PublicationCases.lean',q/'joined/PublicationCases.lean')
  assert run([sdk/'lean','-DwarningAsError=true','PublicationCases.lean'],q/'joined',more={'LEAN_PATH':str(q/'joined')})==(cee/'retry/retry-controls.log').read_bytes()
  p=repo/'research/production-cli-parity/provider-name-retention/source-public/integrated-b192/controls.py'
  run(['python3',p,repo,sdk,d/'provider'],output='provider-controls.log')
  if args.native:run(['python3',p,repo,sdk,d/'provider',args.native.resolve()],output='provider-native.json')
  print('Verified unchanged four public contracts,19 kernel roots and original control populations on027b.')
if __name__=='__main__':main()
