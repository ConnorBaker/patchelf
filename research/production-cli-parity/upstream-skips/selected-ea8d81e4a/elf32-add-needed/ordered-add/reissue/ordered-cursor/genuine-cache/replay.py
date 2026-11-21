"""Recover exact existing inputs, run four upstream commands and optional real readers."""
import argparse,hashlib,io,json,os,resource,subprocess,tarfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for n in ['repo','upstream','out']:p.add_argument('--'+n,type=Path,required=True)
p.add_argument('--lean',type=Path);p.add_argument('--imports',type=Path)
a=p.parse_args();a.out.mkdir(exist_ok=False);(a.out/'inputs').mkdir()
assert hashlib.sha256(a.upstream.read_bytes()).hexdigest()=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
base='research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add/reissue/cross-operations/'
b=subprocess.check_output(['git','show','2dcaf38d2:'+base+'emitted-files.tar.gz'],cwd=a.repo)
with tarfile.open(fileobj=io.BytesIO(b),mode='r:gz') as t:
 for n in ['add-needed-anchor','add-needed-anchor-stripped']:(a.out/'inputs'/n).write_bytes(t.extractfile('native/'+n+'-c5b/foo-bar').read())
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
rows=[]
for source in (a.out/'inputs').iterdir():
 original=source.read_bytes()
 for label,args in [('build-only',['--build-resolution-cache']),('set-and-build',['--set-rpath','$ORIGIN','--build-resolution-cache'])]:
  target=a.out/(source.name+'-'+label);target.write_bytes(b'SENTINEL');target.chmod(0o640)
  r=subprocess.run([str(a.upstream),*args,'--output',str(target),str(source)],capture_output=True,text=True,cwd=a.out)
  assert source.read_bytes()==original
  if r.returncode:assert target.read_bytes()==b'SENTINEL' and target.stat().st_mode&0o777==0o640
  rows.append({'source':source.name,'source_sha256':hashlib.sha256(original).hexdigest(),'argv':args,'destination':target.name,'status':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'output_sha256':hashlib.sha256(target.read_bytes()).hexdigest(),'output_size':target.stat().st_size,'unchanged':target.read_bytes()==original,'sentinel_preserved':target.read_bytes()==b'SENTINEL'})
(a.out/'commands.json').write_text(json.dumps(rows,indent=2)+'\n')
if a.lean:
 assert a.imports
 text=Path(__file__).with_name('Observe.lean.in').read_text().replace('@ROOT@',json.dumps(str(a.out.resolve())+'/'))
 f=a.out/'Observe.lean';f.write_text(text)
 r=subprocess.run([str(a.lean),str(f)],env=dict(os.environ,LEAN_PATH=str(a.imports)),capture_output=True,text=True)
 (a.out/'observe.log').write_text(r.stdout+r.stderr);assert r.returncode==0
print('PASS: four upstream commands and source preservation recorded')
