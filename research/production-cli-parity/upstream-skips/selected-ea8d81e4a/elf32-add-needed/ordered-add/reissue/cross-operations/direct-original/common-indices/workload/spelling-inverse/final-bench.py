import sys
from pathlib import Path
import os,subprocess,json,sys
d=Path(os.environ['D'])
k=Path(os.environ['K'])
records=[]
prior_errors=None
for tier in (['lower','image','image','lower'] if '--image' in sys.argv else ['lower','compact','compactHash','compactHash','compact','lower']):
    result=subprocess.run([k/'lean','--run',d/'FamilyBench.lean',d],text=True,capture_output=True,env=dict(os.environ,LEAN_PATH=str(d/tier)))
    if result.returncode: raise RuntimeError(result.stdout+'\n'+result.stderr)
    err=result.stderr.replace(str(d),'INPUT_ROOT')
    if prior_errors is None: prior_errors=err
    assert err==prior_errors and err.count('version-table observers require allocating writer')==4 and err.count('missing-input')==4, err
    lines=result.stdout.strip().splitlines()
    assert len(lines)==7,lines
    for line in lines:
        src,n,us,ticks=line.split()
        rec=dict(tier=tier,source=src,calls=int(n),elapsed_us=int(us),cpu_ticks=int(ticks),hz=os.sysconf('SC_CLK_TCK'))
        records.append(rec)
        print(json.dumps(rec),flush=True)
(d/(('image-' if '--image' in sys.argv else '')+'final-times.json')).write_text(json.dumps({'trials':records,'refusals':prior_errors},indent=2)+'\n')
