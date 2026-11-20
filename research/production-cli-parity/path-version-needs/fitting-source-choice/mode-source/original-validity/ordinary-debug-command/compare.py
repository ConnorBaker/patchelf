"""Check expected observations on the actual commands at each release."""
from pathlib import Path
import json,sys,gzip
def load(path):return json.loads(Path(path).read_text())
d=Path(sys.argv[1]);p=Path(sys.argv[2]);p.mkdir(exist_ok=True)
receipts={}
for release in ('original3b','fixed','upstream'):
 base=load(d/release/'report.json');obj=load(d/(release+'-tag')/'report.json')
 assert base['product']==obj['product']
 base['inputs'].update(obj['inputs']);base['cases'].update(obj['cases'])
 assert len(base['cases'])==60
 receipts[release]=base
 dest=p/(release+'.json.gz');blob=gzip.compress((json.dumps(base,sort_keys=True,indent=2)+'\n').encode(),mtime=0)
 if dest.exists():
  ref=json.loads(gzip.decompress(dest.read_bytes()));assert ref['inputs']==base['inputs'] and ref['cases']==base['cases']
 else:dest.write_bytes(blob)
for k,r in receipts['fixed']['cases'].items():
 base,sw=k.rsplit('/',1);old=receipts['original3b']['cases'];cpp=receipts['upstream']['cases']
 def behavior(x):return {i:v for i,v in x.items() if i!='stderr'}
 assert behavior(r)==behavior(old[base+'/silent']),k
 assert r['stderr']==old[base+('/silent' if sw=='silent' else '/env-empty')]['stderr'],k
 assert behavior(cpp[k])==behavior(cpp[base+'/silent']),k
 assert r['stdout']==old[k]['stdout']==cpp[k]['stdout']==''
print('60 unchanged incumbent quiet behaviors, 60 upstream logging-invariance checks')
