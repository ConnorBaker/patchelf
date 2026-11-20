"""Replay five exact ordinary compound calls; inputs remain unchanged."""
import argparse,hashlib,json,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ['imports','lake','mathlib','driver','apt','ordinary','wider','out']:p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False);here=Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}};env['LEAN_PATH']=str(a.imports.resolve());rows=[]
assert sha(a.driver)=='d9c9a0ad744b6b665bc068e3b6e4e4112d7803d510829edd3a070efc82534104'
for i,c in enumerate(json.loads((here/'cases.json').read_text())):
 src=getattr(a,c['role']).resolve();before=sha(src);assert before==c['source_sha256'];mid=(a.out/f'{i}.set').resolve();dst=(a.out/f'{i}.removed').resolve();cmd=[str(a.lake.resolve()),'env','lean','-DmaxHeartbeats=200000','--run',str(a.driver.resolve()),str(src),bytes.fromhex(c['request_utf8_hex']).decode(),str(mid),str(dst)];r=subprocess.run(cmd,cwd=a.mathlib.resolve(),env=env,capture_output=True,text=True,timeout=180);record=dict(case=c,command=cmd,exit=r.returncode,stdout=r.stdout,stderr=r.stderr);rows.append(record);(a.out/'report.json').write_text(json.dumps(rows,indent=2)+'\n');assert r.returncode==0 and not r.stdout and not r.stderr,record;assert sha(mid)==c['middle_sha256']and sha(dst)==c['removed_sha256']and sha(src)==before
print('five exact compound cases pass')
