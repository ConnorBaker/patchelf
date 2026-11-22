import json,os,subprocess as sp,sys
from pathlib import Path
d=Path(__file__).resolve().parent;files=[x['path'] for x in json.loads((d/'corpus.json').read_text())]
lean=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin/lean'
if sys.argv[1]=='Checks':
 prev=d/'previous';prev.mkdir(exist_ok=True)
 for i,f in enumerate(files):
  for n,e in [('old',d/'old'),('up',Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf')]:
   target=prev/f'{i}-{n}'
   if not target.exists():sp.run([e,'--add-needed','$ORIGIN/libaudit917.so','--output',target,f],capture_output=True)
sp.run([lean,'--run',sys.argv[1]+'.lean',*files],env=os.environ|dict(LEAN_PATH=str(d/'upper')),check=True)
