"""Reuse the exact f664 MIPS proof sources against joined 0b94; no product build."""
import argparse,json,subprocess,sys,tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--repo',type=Path,required=True)
p.add_argument('--sdk',type=Path,required=True)
p.add_argument('--lib',type=Path,required=True)
p.add_argument('--proof-tier',type=Path)
p.add_argument('--report',type=Path)
p.add_argument('--tmp-parent',type=Path,default=Path('/dev/shm'))
a=p.parse_args();here=Path(__file__).resolve().parent;base=json.loads((here/'base.json').read_text())
with tempfile.TemporaryDirectory(prefix='mips-joined-replay-',dir=a.tmp_parent)as tmp:
 t=Path(tmp)
 for name in ['replay.py','fixtures.py','Regression.lean','source-overrides.tar.gz','sources.json.gz']:
  b=subprocess.check_output(['git','-C',a.repo,'show',base['revision']+':'+base['path']+'/'+name])
  if name=='replay.py':
   old=b"'f6645b382e4a20170597d276320fb18972cc3a0e'";assert b.count(old)==1
   b=b.replace(old,b"'0b94babb4b7da43fda713e8df01c111b86a35556'")
  (t/name).write_bytes(b)
 for name in ['bindings.json.gz','cases.log','cases.stderr']:(t/name).write_bytes((here/name).read_bytes())
 cmd=[sys.executable,str(t/'replay.py'),'--repo',str(a.repo.resolve()),'--sdk',str(a.sdk.resolve()),'--lib',str(a.lib.resolve()),'--tmp-parent',str(a.tmp_parent.resolve())]
 if a.proof_tier:cmd+=['--proof-tier',str(a.proof_tier.resolve())]
 if a.report:cmd+=['--report',str(a.report.resolve())]
 subprocess.run(cmd,check=True)
 subprocess.run([sys.executable,str(here/'debug.py'),'--repo',str(a.repo.resolve()),'--sdk',str(a.sdk.resolve()),'--lib',str(a.lib.resolve()),'--tmp-parent',str(a.tmp_parent.resolve())],check=True)
