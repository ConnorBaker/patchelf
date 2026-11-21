"""Restore verified editors and replay controls; --suites adds the exact160+properties.
--build requests a new clean normal build instead of restoring the frozen executable.
The caller owns its stage and, with --suites, the two fixed fixture roots until review.
"""
from pathlib import Path
import argparse,io,gzip,hashlib,json,os,shutil,subprocess,sys,tarfile
p=argparse.ArgumentParser()
for n in ['repo','stage','sdk']:p.add_argument('--'+n,required=True,type=Path)
p.add_argument('--cli',type=Path);p.add_argument('--build',action='store_true');p.add_argument('--suites',action='store_true');a=p.parse_args();H=Path(__file__).resolve().parent;D=a.stage.resolve();D.mkdir();R=a.repo.resolve();meta=json.loads((H/'archive.json').read_text());rev=meta['product'];cache=Path.home()/'.cache/patchelf-research';prefix='research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add/registered-batch/native-298e41ad'
def run(cmd,**kw):subprocess.run(list(map(str,cmd)),check=True,**kw)
def extract(data,dst,strip=None):
 with tarfile.open(fileobj=io.BytesIO(data))as t:
  if strip:
   for m in t.getmembers():
    if m.isfile():
     q=dst/Path(m.name).relative_to(strip);q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(t.extractfile(m).read())
  else:t.extractall(dst,filter='data')
def restore(h,dest):
 with dest.open('wb')as f:run(['zstd','-qdc',cache/'verified-native'/h/'patchelf.zst'],stdout=f)
 assert hashlib.sha256(dest.read_bytes()).hexdigest()==h;dest.chmod(0o555)
recipe=D/'recipe';recipe.mkdir();extract(subprocess.check_output(['git','-C',R,'archive','925cd97d5e0362de1a9201ccf620cebde81f457e',prefix]),recipe,prefix)
if a.build:
 assert a.cli is not None,'--build requires pinned --cli'
 with(D/'build.log').open('wb')as f:run(['sh',recipe/'build.sh',R,D,a.sdk,a.cli,rev],stdout=f,stderr=subprocess.STDOUT)
 shutil.copyfile(D/'product/lean/.lake/build/bin/patchelf',D/'native');(D/'native').chmod(0o555)
 assert hashlib.sha256((D/'native').read_bytes()).hexdigest()==meta['native']
else:
 restore(meta['native'],D/'native');b=D/'product/lean/.lake/build/bin';b.mkdir(parents=True);shutil.copyfile(D/'native',b/'patchelf');(b/'patchelf').chmod(0o555)
restore(meta['baselineNative'],D/'previous');extract((H/'section-inputs.tar.gz').read_bytes(),D);shutil.copyfile(H/'boundary-native.py',D/'boundary-native.py');run([sys.executable,D/'boundary-native.py'])
old=json.loads((H/'boundaries.json').read_text());fresh=json.loads((D/'boundaries.json').read_text());keys=['exit','stdout','stderr','sourceSHA','sourceUnchanged','outputSHA','mode','before','guestBefore','after','guestAfter','changedBytes','size','sentinel']
assert len(old)==len(fresh)==28
for x,y in zip(old,fresh):assert {k:x.get(k)for k in keys}=={k:y.get(k)for k in keys},(x['case'],x['editor'])
run([sys.executable,H/'proof-replay.py','--repo',R,'--sdk',a.sdk,'--out',D/'fresh-proof-replay.json'])
if a.suites:
 for name in ['/tmp/patchelf-c6-suite-yIs0vx3G','/tmp/patchelf-production-suite-mo5suxcq']:assert not Path(name).exists(),name
 run(['sh',recipe/'fixtures.sh',D,R]);shutil.rmtree(D/'local');(D/'local').mkdir();extract(subprocess.check_output(['git','-C',R,'archive',rev,'lean/tests','tests']),D/'local');shutil.copytree(recipe/'parent',D/'parent');shutil.copyfile(recipe/'suite160.py',D/'suite160.py')
 with(D/'suite-run.log').open('wb')as f:run([sys.executable,D/'suite160.py',D,R,rev],stdout=f,stderr=subprocess.STDOUT)
 j=json.load(gzip.open(D/'suite.json.gz'));old=json.load(gzip.open(H/'suite.json.gz'));assert all(j[k]==old[k]for k in ['official','local','property','fixtures','tools','officialScripts','localScripts'])
print('PASS exact native boundary28 + fresh proof15; suites160+properties also passed if --suites. Caller owns stage and any created fixture roots.')
