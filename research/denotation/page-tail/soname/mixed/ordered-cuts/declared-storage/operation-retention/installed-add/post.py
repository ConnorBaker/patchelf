from pathlib import Path
import time,sys,subprocess as sp,json
d=Path(__file__).resolve().parent
while sum(1 for f in d.glob('shared-??.json'))<42: time.sleep(2)
for f in ['auditshared.py','diff.py','dso-final.py']:
 sp.run([sys.executable,'-B',d/f],check=True)
assert len((d/'after.log').read_text().splitlines())==42
for line in (d/'after.log').read_text().splitlines():assert line.endswith('Except.ok []'),line
data=json.loads((d/'dso-final.json').read_text())
assert len(data)==20
for a,b in zip(data[::2],data[1::2]):
 assert a[0]==b[0] and a[3]==b[3]==0,(a,b)
 x,y=json.loads(a[4]),json.loads(b[4]);assert x['value']==y['value'] and x['provider'] is None and y['provider']==917
print('Final retained spans and 10 DSO matched libraries passed.')
