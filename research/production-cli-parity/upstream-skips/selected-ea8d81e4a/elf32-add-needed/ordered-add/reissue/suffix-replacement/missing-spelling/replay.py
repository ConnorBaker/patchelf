"""Replay the missing-name layout trial on an exact 912e normal Main tier."""
import argparse,gzip,hashlib,io,json,os,shutil,subprocess as sp,tarfile,tempfile
from pathlib import Path
args=argparse.ArgumentParser()
for key in ['repo','sdk','lower']:args.add_argument('--'+key,type=Path,required=True)
args.add_argument('--guestkit',type=Path)
args.add_argument('--public-parent',type=Path,help='source-bound 3f1a9cb6b public tier for the additional placement proof')
a=args.parse_args();pkg=Path(__file__).resolve().parent;sdk=a.sdk.resolve();repo=a.repo.resolve();base=a.lower.resolve()
product=(pkg/'product').read_text().strip();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def blob(rev,p):return sp.check_output(['git','-C',repo,'show',rev+':'+p])
root='research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add'
lower=json.loads(gzip.decompress(blob('3f1a9cb6b',root+'/reissue/suffix-replacement/joint-index/on-912e/main.gz')))
with tempfile.TemporaryDirectory(prefix='missing-needed-') as tmp:
 d=Path(tmp);w=d/'work';w.mkdir();env=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+':'+os.environ['PATH'])
 for n,r in lower.items():
  stem=n.replace('.','/')
  for e,h in {'.lean':r['source'],**r['facets']}.items():
   src=base/(stem+e);dst=w/(stem+e);assert sha(src)==h,(n,e);dst.parent.mkdir(parents=True,exist_ok=True)
   shutil.copyfile(src,dst)
 (d/'version').write_bytes(blob('912e9c71f','version'))
 f='Patchelf/CLI/Flags.lean'
 sp.run(['patch','-p2','--batch','--forward','-i',pkg/'product.patch'],cwd=w,check=True)
 assert sha(w/f)==json.load(gzip.open(pkg/'actual-placement.gz'))['Patchelf.CLI.Flags']['source']
 for flag in [f,'Patchelf/Main.lean']:
  sp.run([sdk/'lean','-DwarningAsError=true','-o',flag[:-5]+'.olean',flag],cwd=w,env=env,check=True)
 with tarfile.open(fileobj=io.BytesIO(blob('b7fcc6ba2',root+'/registered-batch/native-ceeccc32/grouped-inputs.tar.gz')))as z:
  for p in ['add-needed-anchor.2','add-needed-anchor-stripped.2','libfoo.so','libbar.so']:z.extract('data/'+p,d,filter='data')
 for tag,env0 in [('old',{**env,'LEAN_PATH':str(base)}),('new',env)]:
  run=sp.run([sdk/'lean','-DwarningAsError=true',pkg/'KeepCases.lean'],cwd=d,env={**env0,'OUTPUT_KIND':tag},stdout=sp.PIPE,stderr=sp.STDOUT,check=True)
  assert run.stdout==(pkg/('keep-'+tag+'.log')).read_bytes()
 files=list((d/'data').glob('*.new'));assert len(files)==10 and all(x.read_bytes()==x.with_suffix('.old').read_bytes() for x in files)
 for n in ['Missing.lean','ReserveMissing.lean','ComposeMissing.lean','MissingRun.lean']:
  sp.run([sdk/'lean','-DwarningAsError=true',pkg/n],cwd=d,env=env,check=True)
 for n in ['add-needed-anchor.2','add-needed-anchor-stripped.2']:
  x=d/'data'/n
  out=Path(str(x)+'.missing-normal')
  assert out.read_bytes()==Path(str(x)+('.missing-combinedcompact' if 'stripped' in n else '.missing-combinedsparse')).read_bytes()
  assert sha(out)==json.loads((pkg/'guests.json').read_text())[n]['output']
 with tarfile.open(fileobj=io.BytesIO(blob('3f1a9cb6b',root+'/reissue/suffix-replacement/joint-index/on-912e/controls.tar.gz')))as z:
  z.extract('data/witnessed.split',d,filter='data')
 sp.run(['python3',pkg/'partial-name.py'],cwd=d,check=True)
 compare=sp.run([sdk/'lean',pkg/'MissingDuplicate.lean'],cwd=d,env=env,check=True,stdout=sp.PIPE,stderr=sp.STDOUT)
 assert compare.stdout==(pkg/'missing-duplicate.log').read_bytes()
 if a.public_parent:
  sp.run(['python3',pkg/'partial.py','--sdk',sdk,'--candidate',w,'--cases',d,'--parent',a.public_parent.resolve()],check=True)
 if a.guestkit:
  os.symlink(a.guestkit.resolve(),d/'guestkit');g=json.loads(sp.check_output(['python3',pkg/'missing-guest.py'],cwd=d))
  for z in g.values():z['different_original_positions_in_common_prefix']=len(z.pop('delta'))
  assert g==json.loads((pkg/'guests.json').read_text())
 print('Two original-source fixtures, two normal emitted files, three allocating layouts and nine preexisting writer routes checked.')
