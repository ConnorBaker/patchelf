"""Capture candidate publication effects; compare frozen source-bound selected/e3ba results."""
import json,subprocess as sp,sys,hashlib
from pathlib import Path
s=Path(sys.argv[1]);native=Path(sys.argv[2]);w=s/'publication';out={}
for case in ['40','43','96','both','full','io','chmod','original','plain','adaptive','tight','keep','default']:
 p=sp.run([sys.executable,w/'controls.py','final',case,native],capture_output=True,text=True,check=True,timeout=180)
 print(p.stdout,end='',flush=True);out[case]=json.loads((w/f'final-{case}.json').read_text())
(s/'publication-native.json').write_text(json.dumps({'nativeSHA':hashlib.sha256(native.read_bytes()).hexdigest(),'cases':out},indent=2)+'\n')
