"""Five finite actual joined Main DEBUG controls, separate from the grouped proof."""
import argparse,hashlib,json,os,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--log',type=Path)
p.add_argument('--repo',type=Path,required=True)
p.add_argument('--sdk',type=Path,required=True)
p.add_argument('--lib',type=Path,required=True)
p.add_argument('--tmp-parent',type=Path,default=Path('/dev/shm'))
a=p.parse_args();here=Path(__file__).resolve().parent;expected=json.loads((here/'debug.json').read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix='mips-debug-joined-',dir=a.tmp_parent)as tmp:
 t=Path(tmp);subprocess.run(['python3',here/'debug-fixtures.py',a.repo.resolve(),t/'debug-inputs'],check=True);(t/'debug-outputs').mkdir();env={**os.environ,'PATH':str(a.sdk.resolve()/'bin')+':'+os.environ['PATH'],'LEAN_PATH':str(a.lib.resolve()),'MIPS_DEBUG_CASES':str(t)}
 before={n:sha(t/'debug-inputs'/n)for n in expected}
 proc=subprocess.run([a.sdk.resolve()/'bin/lean',here/'DebugCases.lean'],cwd=t,env=env,capture_output=True,text=True);assert proc.returncode==0,(proc.stdout,proc.stderr)
 if a.log:a.log.write_text(proc.stdout+proc.stderr)
 for n,r in expected.items():
  middle=proc.stdout.split('CASE '+n+' BEGIN\n',1)[1];diagnostic,end=middle.split('CASE '+n+' END ',1);actual=[int(end.splitlines()[0]),diagnostic.strip(),sha(t/'debug-outputs'/n)]
  assert actual==r['actual'],(n,actual,r)
  assert before[n]==r['input']==sha(t/'debug-inputs'/n),n
 print('Five finite actual0834265e Main DEBUG controls:3 exact publications,2 exact refusals; originals unchanged')
