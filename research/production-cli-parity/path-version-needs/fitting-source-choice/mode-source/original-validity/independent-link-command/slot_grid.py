from pathlib import Path
import argparse,json,subprocess,sys,os
p=argparse.ArgumentParser();p.add_argument('folder',type=Path);p.add_argument('alternate');a=p.parse_args()
for series in ['f8','f676']:
 root=a.folder/series
 rec=json.loads((root/'receipt.json').read_text())
 rows={}
 for stem in sorted(rec['sources']):
  names=[stem+'.so']+[stem+'-'+m+'.out' for m in ('rpath','runpath') if not rec['results'][stem+'-'+m]['sentinel']]
  if series=='f8':
   names+=sorted(x.name for x in root.glob(stem+'-lower-*.so'))
  for name in names:
   r=subprocess.run([sys.executable,str(Path(__file__).with_name('slot_probe.py')),str(root/name)],capture_output=True,text=True,env=dict(os.environ,LD_LIBRARY_PATH=a.alternate))
   assert r.returncode==0,(r.stderr,name);rows[name]=json.loads(r.stdout)
   assert rows[name]['physicalEqual']
 (root/'slot-values.json').write_text(json.dumps(rows,indent=2)+'\n')
