"""Replay the predecessor's eight standalone Main outputs and source-qualification grid."""
import subprocess,sys,os
from pathlib import Path
d,w,sdk,repo=(Path(p).resolve() for p in sys.argv[1:])
old='11818edcc:research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/'
def git(name):return subprocess.check_output(['git','-C',repo,'show',old+name])
for f in ['ordinary.py','commands.json','StandaloneCases.lean','standalone.log']:
 (d/f).write_bytes(git(f))
subprocess.run([sys.executable,d/'ordinary.py',d,w,sdk,repo],cwd=d,check=True)
out=subprocess.check_output([sdk/'lean','-s','131072','-DwarningAsError=true',d/'StandaloneCases.lean'],cwd=d,env=dict(os.environ,LEAN_PATH=str(w),ELF_FILES=str(d/'ordinary-fixtures')))
assert out==(d/'standalone.log').read_bytes()
print('Verified the six standalone qualifier dispositions.')
