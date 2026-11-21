"""Reuse the exact f664 MIPS proof sources against final 0834265e; no product build."""
import argparse,json,subprocess,sys,tempfile,gzip,hashlib,tarfile,io
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--repo',type=Path,required=True)
p.add_argument('--sdk',type=Path,required=True)
p.add_argument('--lib',type=Path,required=True)
p.add_argument('--proof-tier',type=Path)
p.add_argument('--report',type=Path)
p.add_argument('--tmp-parent',type=Path,default=Path('/dev/shm'))
a=p.parse_args();here=Path(__file__).resolve().parent;base=json.loads((here/'base.json').read_text())
with tempfile.TemporaryDirectory(prefix='mips-final-replay-',dir=a.tmp_parent)as tmp:
 t=Path(tmp)
 for name in ['replay.py','fixtures.py','Regression.lean','source-overrides.tar.gz','sources.json.gz']:
  b=subprocess.check_output(['git','-C',a.repo,'show',base['revision']+':'+base['path']+'/'+name])
  if name=='replay.py':
   old=b"'f6645b382e4a20170597d276320fb18972cc3a0e'";assert b.count(old)==1
   b=b.replace(old,b"'0834265e405e6e8a8ccaab78c8fdb642c58a1a6c'")
  (t/name).write_bytes(b)
 manifest=json.loads(gzip.decompress((t/'sources.json.gz').read_bytes()))
 with tarfile.open(fileobj=io.BytesIO(gzip.decompress((t/'source-overrides.tar.gz').read_bytes()))) as ar:
  overrides={m.name:ar.extractfile(m).read() for m in ar.getmembers()}
 for n in ['ModeFile','ModePublication']:
  b=(here/'source'/(n+'.lean')).read_bytes();overrides[n+'.lean']=b
  manifest['sources'][n]['sha256']=hashlib.sha256(b).hexdigest()
  manifest['sources'][n]['blob']=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
 (t/'sources.json.gz').write_bytes(gzip.compress(json.dumps(manifest,sort_keys=True).encode(),mtime=0))
 buf=io.BytesIO()
 with tarfile.open(fileobj=buf,mode='w') as ar:
  for n,b in sorted(overrides.items()):
   member=tarfile.TarInfo(n);member.size=len(b);ar.addfile(member,io.BytesIO(b))
 (t/'source-overrides.tar.gz').write_bytes(gzip.compress(buf.getvalue(),mtime=0))
 for name in ['bindings.json.gz','cases.log','cases.stderr']:(t/name).write_bytes((here/name).read_bytes())
 cmd=[sys.executable,str(t/'replay.py'),'--repo',str(a.repo.resolve()),'--sdk',str(a.sdk.resolve()),'--lib',str(a.lib.resolve()),'--tmp-parent',str(a.tmp_parent.resolve())]
 if a.proof_tier:cmd+=['--proof-tier',str(a.proof_tier.resolve())]
 if a.report:cmd+=['--report',str(a.report.resolve())]
 subprocess.run(cmd,check=True)
 subprocess.run([sys.executable,str(here/'debug.py'),'--repo',str(a.repo.resolve()),'--sdk',str(a.sdk.resolve()),'--lib',str(a.lib.resolve()),'--tmp-parent',str(a.tmp_parent.resolve())],check=True)
