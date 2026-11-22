"""Use the shared source-event harness and compare its native outcomes to frozen VM/source facts."""
from pathlib import Path
import hashlib,json,os,subprocess as sp,sys
s=Path(__file__).resolve().parent;native=Path(sys.argv[1]).resolve();facts=Path(sys.argv[2]).resolve()
expected=json.loads(facts.read_text());results={};os.umask(0o002)
for case in ['40','43','96','both','full','io','chmod','original','plain','adaptive','tight','keep','default']:
 results[case]={}
 for engine,exe in [('old',s/'selected'),('final',native)]:
  p=sp.run([sys.executable,s/'controls.py',engine,case,exe],capture_output=True,text=True,check=True,timeout=360)
  print(p.stdout,end='',flush=True)
  v=json.loads((s/(engine+'-'+case+'.json')).read_text());want=expected[case][engine];dest=s/'inputs'/(engine+'-'+case+'.out')
  for key in ['rc','out','original','stdout']:
   assert v[key]==want[key],(case,engine,key,v[key],want[key])
  assert v['err'].replace(str(dest),'DEST')==want['err'],(case,engine,'err',v['err'],want['err'])
  if case not in ['io','chmod']:
   for key in ['size','mode']:assert v[key]==want[key],(case,engine,key,v[key],want[key])
  if case in ['io','chmod','full']:
   v['destinationOpenAttempts']=len(v['writes']);assert v['destinationOpenAttempts']==want['destinationOpenAttempts'],(case,engine,'opens',v['writes'])
  if case=='full':assert 'EFBIG' in v['deviceErrors']
  if case=='chmod':assert len(v['chmodAttempts'])==want['chmodAttempts']
  results[case][engine]=v
(s/'native-controls.json').write_text(json.dumps({'factsSHA':hashlib.sha256(facts.read_bytes()).hexdigest(),'binaries':{'selected':hashlib.sha256((s/'selected').read_bytes()).hexdigest(),'native':hashlib.sha256(native.read_bytes()).hexdigest()},'umask':'0o002','cases':results},indent=2)+'\n')
print('PASS26 native controls matched all frozen source/VM outputs and destination-open/chmod counts')
