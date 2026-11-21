"""Apply the verified optional-role source law to the actual joined normal caller."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

stage, lib, sdk, repo, prior = (Path(x).resolve() for x in sys.argv[1:])
stage.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_PATH=f'{stage}:{lib}', PATH=str(sdk)+':'+os.environ['PATH'])
for mod in ['Parametric', 'LegacyClient', 'Instances', 'Axioms', 'Control']:
    shutil.copyfile(prior/(mod+'.lean'), stage/(mod+'.lean'))
def run(argv):
    return subprocess.check_output(argv, cwd=stage, env=env)
run([sdk/'lean', '-DwarningAsError=true', '-o', 'Parametric.olean', 'Parametric.lean'])
run([sdk/'leanchecker', 'Parametric'])
run([sdk/'lean', '-DwarningAsError=true', 'LegacyClient.lean'])
run([sdk/'lean', 'Instances.lean'])
assert run([sdk/'lean','Axioms.lean'])==(prior/'theorem.log').read_bytes()
provider = stage/'provider.py'
provider.write_bytes(run(['git','-C',repo,'show','317c7a1e7:research/production-cli-parity/dual-path-provider/replay.py']))
runpy.run_path(str(prior/'guests.py'))['guests'](stage,provider)
assert run([sdk/'lean','--run','Control.lean'])==(prior/'control.log').read_bytes()
# Reuse the historical expected normal files and diagnostics. The parent driver
# executes its reference and candidate for every row; a known immutable reference
# receipt lets this recheck execute only the new process once per source/request.
driver = stage/'Run.lean'
driver.write_text('import Patchelf.Main\n')
rows = json.loads((prior/'process-literal.json').read_text())
import hashlib
for row in rows:
    dest = stage/'out'
    dest.write_bytes(b'destination')
    cmd = [sdk/'lean','--run',driver,*(['--force-rpath'] if row['force'] else []),
           '--set-rpath',bytes.fromhex(row['raw']).decode(),'--output',dest,stage/(row['file']+'.so')]
    r = subprocess.run(cmd, env=env, cwd=stage, capture_output=True)
    assert (r.returncode,r.stderr.decode(),r.stdout,dest.stat().st_size,
            hashlib.sha256(dest.read_bytes()).hexdigest())==(row['code'],row['error'],b'',row['size'],row['sha256']),row
print('Optional-role kernel, compatibility clients, 40 source goals and',len(rows),'exact command outcomes passed')
