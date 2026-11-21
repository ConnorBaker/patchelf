import gzip,json
from pathlib import Path
p=Path(__file__).parent
native=json.loads(gzip.decompress((p/'native-results.json.gz').read_bytes()))
repair=json.loads(gzip.decompress((p/'repair-results.json.gz').read_bytes()))
assert len(native['files'])==38
runs=[g for f in native['files'] for g in f.get('guests',[])]
assert len(runs)==140 and all(g['status']==0 for g in runs)
wrong=[f for f in native['files'] if f['editor']=='c5b' and f['operation'] in ['remove-foo','remove-bar','replace-foo-bar']]
assert len(wrong)==6
for f in wrong:
 assert f['runtime']==f['expected'] and f['fixed']==['libbar.so','libfoo.so','libc.so.6'] and not f['both_requested']
 listing=f['loader_list'];assert listing['status']==0 and 'libbar.so' in listing['stdout']
 assert ('libfoo.so' in listing['stdout']) == (f['operation']=='remove-bar')
 assert all(not g['both_requested'] for g in f['guests'])
assert len(repair)==6 and sum(len(f['runs']) for f in repair)==72
for f in repair:
 assert f['clients']==[f['expected'],f['expected']]
 expected='_DYNAMIC'+''.join(' '+s for s in f['expected'])+'\nPT_DYNAMIC'+''.join(' '+s for s in f['expected'])+'\n'
 for g in f['runs']:
  required=g['withdrawn']=='libbar.so' or (g['withdrawn']=='libfoo.so' and f['file'].endswith('.2-bar'))
  assert (g['status']==127 and g['withdrawn'] in g['stderr']) if required else (g['status']==0 and g['stdout']==expected)
print('PASS: 6 native semantic counterexamples/140 guest runs; 6 VM repairs/72 guest controls')
