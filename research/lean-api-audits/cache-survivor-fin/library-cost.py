from pathlib import Path
import subprocess,os,json,concurrent.futures,hashlib
D=Path(__file__).parent;M=Path('/tmp/patchelf-cache-owner-joint-4hlifGOR/mathlib429');S=Path('/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64');env=os.environ.copy();env['LEAN_PATH']=(D/'lean-path.txt').read_text();roots=[M]+list((M/'.lake/packages').iterdir());seen={};pending=[M/'Mathlib/Logic/Equiv/Fin/Basic.lean']
def row(f):
 deps=subprocess.check_output([S/'bin/lean','--deps',f],env=env,text=True).splitlines();children=[]
 for line in deps:
  p=Path(line)
  for r in roots:
   base=r/'.lake/build/lib/lean'
   if p.is_relative_to(base):
    src=r/p.relative_to(base).with_suffix('.lean');assert src.exists(),src;children.append(src);break
 b=f.read_bytes();return str(f),{'sha':hashlib.sha256(b).hexdigest(),'physical':len(b.splitlines()),'nonblank':sum(bool(l.strip()) for l in b.splitlines()),'deps':list(map(str,children))}
while pending:
 with concurrent.futures.ThreadPoolExecutor(6) as ex:batch=dict(ex.map(row,pending))
 seen.update(batch);pending=sorted({Path(c) for r in batch.values() for c in r['deps'] if c not in seen})
(D/'library-cost.json').write_text(json.dumps({'mathlibPin':subprocess.check_output(['git','-C',M,'rev-parse','HEAD'],text=True).strip(),'nodes':len(seen),'physical':sum(r['physical'] for r in seen.values()),'nonblank':sum(r['nonblank'] for r in seen.values()),'records':seen},indent=2));print(len(seen),sum(r['physical'] for r in seen.values()))
