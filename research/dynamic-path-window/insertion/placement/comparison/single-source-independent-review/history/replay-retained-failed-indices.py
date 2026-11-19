from pathlib import Path
import os,subprocess,json,hashlib,tempfile
w=Path(__file__).parent;b=Path('/tmp/patchelf-newtext-final-review-m04lug67');out=Path(tempfile.mkdtemp(prefix='retained-controls-',dir=w));env={k:v for k,v in os.environ.items() if k in ['PATH','HOME','TMPDIR','LANG','LC_ALL','ELAN_HOME']};env['LEAN_PATH']=str(w/'imports');rows=[]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
base=json.load(open(b/'retained-controls/report.json'))
for old in base['cases']:
 cmd=old['command'].copy();label=old['label']
 if label.endswith('-strong'):cmd[6]=str(w/'source/SingleSourceRetainedMain.lean')
 if label.endswith('-low'):cmd[6]=str(w/'source/SingleSourceRawMain.lean')
 for j,arg in enumerate(cmd):
  if arg.startswith(str(b/'retained-controls')) and arg.endswith('.elf'):
   p=Path(arg)
   if p.name=='nonzero-empty-name.elf':continue
   cmd[j]=str(out/p.name)
 source=Path(cmd[7]);source_before=sha(source)
 p=subprocess.run(cmd,cwd='/home/connorbaker/Packages/mathlib4',env=env,capture_output=True,text=True,timeout=120)
 assert sha(source)==source_before
 r={'label':label,'command':cmd,'source_sha256':source_before,'exit':p.returncode,'stdout':p.stdout,'stderr':p.stderr};rows.append(r)
 assert p.returncode==old['exit'],r
 if label.endswith('-readers'):assert p.stdout==old['stdout'] and p.stderr==old['stderr'],r
 if label=='alias-strong':assert p.stderr==old['stderr'] and not Path(cmd[8]).exists(),r
 if label in ['ordinary-strong','ordinary-low','alias-low']:
  oldfile=Path(old['command'][8]);newfile=Path(cmd[8]);r['target_sha256']=sha(newfile);assert newfile.read_bytes()==oldfile.read_bytes(),r
 (out/'partial.json').write_text(json.dumps(rows,indent=2)+'\n')
(out/'report.json').write_text(json.dumps({'status':'pass','cases':rows},indent=2)+'\n');print(out/'report.json')
