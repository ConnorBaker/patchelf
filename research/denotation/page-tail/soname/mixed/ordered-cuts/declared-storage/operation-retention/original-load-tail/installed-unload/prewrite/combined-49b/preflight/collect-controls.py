import json,subprocess as sp,shutil,sys,hashlib
from pathlib import Path
s=Path(__file__).parent;w=s/'publication-all';w.mkdir(exist_ok=True);shutil.copytree(s/'publication/inputs',w/'inputs',dirs_exist_ok=True);shutil.copy2(s/'publication/controls.py',w/'controls.py');native=s/'product/lean/.lake/build/bin/patchelf';out={}
for case in ['40','43','96','both','full','io','chmod','original','plain','adaptive','tight','keep','default']:
 out[case]={}
 for engine,exe in [('old',s/'selected'),('final',native)]:
  p=sp.run([sys.executable,w/'controls.py',engine,case,exe],capture_output=True,text=True,check=True,timeout=120);print(p.stdout,end='',flush=True);out[case][engine]=json.loads((w/f'{engine}-{case}.json').read_text())
(s/'publication-all.json').write_text(json.dumps(out,indent=2)+'\n')
