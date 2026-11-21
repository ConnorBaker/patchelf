"""Re-run the other production client of the factored DYNAMIC-capacity helper."""
from pathlib import Path
import hashlib,json,subprocess,sys,tempfile
d,r=map(Path,sys.argv[1:]);g=lambda *a:subprocess.check_output(['git','-C',r,*a]);fixture='research/production-cli-parity/mips-runtime-debug/active-debug-add/adjacent/fixtures.py'
h=lambda b:hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as td:
 w=Path(td);script=w/'fixtures.py';script.write_bytes(g('show','7f1fb4d32:'+fixture));subprocess.run([sys.executable,script,r,w/'files'],check=True)
 rows={}
 for src in sorted((w/'files').glob('*.so')):
  row=rows[src.name]={'source':h(src.read_bytes())}
  for k in ['previous','candidate']:
   out=w/'out';out.write_bytes(b'SENTINEL');p=subprocess.run([d/k,'--add-debug-tag','--output',out,src],capture_output=True)
   row[k]=[p.returncode,p.stderr.decode().strip(),h(out.read_bytes())]
  assert row['previous']==row['candidate']
 assert len(rows)==5
 (d/'debug.json').write_text(json.dumps(rows,sort_keys=True,indent=2))
