from pathlib import Path
import os,subprocess as sp,json,hashlib
from scan import h
d=Path(__file__).resolve().parent
lean=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin/lean'
import time

previous=d/'previous';data=d/'candidate-files';data.mkdir(exist_ok=True);rows=[json.loads((d/f'row-{i:02d}.json').read_text()) for i in range(42)]
cs=[json.loads((d/f'shared-{i:02d}.json').read_text()) for i in range(42)]
bysha={h(f.read_bytes()):f for f in data.iterdir() if f.is_file()}
again=json.loads((d/'first-five.json').read_text()) if (d/'first-five.json').exists() else []
for i,(row,c) in enumerate(zip(rows,cs)):
 if c['exit']:continue
 out=previous/f'{i}-new';src=Path(row['path'])
 if c['sha']==row['editors']['old']['sha']:path=previous/f'{i}-old'
 elif c['sha'] in bysha:path=bysha[c['sha']]
 else:
  path=data/f'fresh-{i}';again.append(i)
  sp.run([lean,'--run',d/'MainOnly.lean','--add-needed','$ORIGIN/libaudit917.so','--output',path,src],env=os.environ|dict(LEAN_PATH=str(d/'shared')),check=True,timeout=600)
 assert h(path.read_bytes())==c['sha'];out.exists() or out.hardlink_to(path)
(d/'extra-for-fresh-validation.json').write_text(json.dumps(again))
s=(d/'Areas.lean').read_text().replace('["old","up"]','["new"]').replace('      let out ← IO.FS.readBinFile s!"previous/{i}-{n}"','      if !(← System.FilePath.pathExists s!"previous/{i}-{n}") then continue\n      let out ← IO.FS.readBinFile s!"previous/{i}-{n}"')
(d/'After.lean').write_text(s)
with (d/'after.log').open('w') as f:sp.run([lean,'--run',d/'After.lean',*[r['path'] for r in rows]],stdout=f,env=os.environ|dict(LEAN_PATH=str(d/'upper')),check=True)
