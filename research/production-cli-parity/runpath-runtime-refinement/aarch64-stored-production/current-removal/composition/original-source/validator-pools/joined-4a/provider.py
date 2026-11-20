import hashlib,json,os,subprocess,sys
from pathlib import Path
native,provider=map(Path,sys.argv[1:3]);provider=provider.resolve()
out={'providerSHA':hashlib.sha256(provider.read_bytes()).hexdigest(),'observations':{}}
for label in ('decoy1518','decoy1519','decoy1540','decoy1541','extent1555','point65008'):
 rows=out['observations'][label]={}
 for stage in ('in','set','repeat','remove'):
  f=(native/label/stage).resolve();env={**os.environ,'LD_DEBUG':'libs'};env.pop('LD_LIBRARY_PATH',None);env.pop('LD_PRELOAD',None)
  r=subprocess.run([f,'--version'],env=env,cwd=provider.parent.parent,capture_output=True,timeout=30)
  names=[line.split('calling init: ',1)[1] for line in r.stderr.decode(errors='replace').splitlines() if 'calling init:' in line and 'libapt-private.so' in line]
  rows[stage]=[r.returncode,r.stdout.decode().strip(),names]
 assert rows['set']==rows['repeat'] and rows['remove']==rows['in'] and rows['in'][1]!=rows['set'][1] and all(v[0]==0 for v in rows.values())
print(json.dumps(out,indent=2))
