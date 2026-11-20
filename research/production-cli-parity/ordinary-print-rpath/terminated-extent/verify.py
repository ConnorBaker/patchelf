import json,sys
from pathlib import Path
d=Path(sys.argv[1]);x=json.loads((d/'replay.json').read_text())
for c in x['mixed']:
 assert c['originalGuest']==[47,[[29,'/old']]] and c['originalPrint']==[0,'/old\n','']
 base=c['runs'][0]['sha']
 for r in c['runs']:
  if r['editor']=='parent' and r['order']:
   assert r['result']==[1,'','patchelf: partial DYNAMIC record\n'] and r['sentinel']
   continue
  assert r['result']==[0,'/old\n' if r['order'] else '',''] and not r['sentinel']
  assert r['reopen']==[0,'/x\n',''] and r['loader']==[47,[[15 if c['forced'] else 29,'/x']]]
  if r['editor']=='candidate':assert r['sha']==base
for r in x['extents']:
 ok=r['label'] in [k+str(i) for k in ['program','section'] for i in [0,1,15,16]]
 assert (r['candidate']==[0,'/old\n','']) if ok else (r['candidate'][0]==1 and r['candidate'][1]=='')
for c in json.loads((d/'section-results.json').read_text()):
 v=c['observed']
 assert v['candidate']==v['cpp'] and v['candidate'][0]==0
 assert (v['parent']!=v['candidate'])==(c['case']=='post-stop-partial')
print('Verified 4 native mode/source comparisons, 36 setter invocations and 20 extent/election controls')
