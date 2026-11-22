from pathlib import Path
import json,time,subprocess as sp,os,hashlib
d=Path(__file__).parent.resolve()
while len(list(d.glob('shared-??.json')))<41:time.sleep(2)
lean=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin/lean'
h=lambda b:hashlib.sha256(b).hexdigest()
want=[]
for i in [10,12,14,16,19]:
 src=json.loads((d/f'row-{i:02d}.json').read_text());c=json.loads((d/f'shared-{i:02d}.json').read_text());f=d/f'candidate-files/verified-repeat-{i}'
 got={h(x.read_bytes()) for x in (d/'candidate-files').iterdir() if x.is_file()}; 
 if c['sha'] in got:continue
 sp.run([lean,'--run',d/'MainOnly.lean','--add-needed','$ORIGIN/libaudit917.so','--output',f,src['path']],env=os.environ|dict(LEAN_PATH=str(d/'shared')),check=True,timeout=600);assert h(f.read_bytes())==c['sha'];want.append(i)
(d/'first-five.json').write_text(json.dumps(want))
