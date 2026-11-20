"""Check a clean replay against this packet's frozen byte and observation receipts."""
import argparse, hashlib, json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('report',type=Path);a=p.parse_args()
r=json.loads(a.report.read_text());here=Path(__file__).resolve().parent
e=json.loads((here/'expected.json').read_text())
assert {k:r['tools'][k]['sha'] for k in e['toolPins']}==e['toolPins']
assert len(r['cases'])==45 and sum(x['command']['exit']==0 for x in r['cases'])==42
actual=[]
for x in r['cases']:
 o=x.get('output');actual.append([x['case'],x['variant'],x['request'],x['sourceObservation']['sha'],x['command']['exit'],o['sha']if o else None])
 if o: assert x['sourceObservation']['native']['exit']==o['native']['exit']==0
 src=a.report.parent/x['source'].removeprefix('WORK/')
 if src.exists():assert hashlib.sha256(src.read_bytes()).hexdigest()==x['sourceObservation']['sha']
assert actual==e['primaryDigests']
assert [[x['source']['sha'],x['output']['sha']]for x in r['reverseOriginal']]==e['reverseDigests']
for x in r['ownersRepeat']:assert x['command']['exit']==0 and x['byteExact']
assert r['pageReader']==e['pageReader']
assert [[x['editor'],x['source'],x['operation'],x['sourceSha'],x['targetSha']]for x in r['mapped']]==e['mappedDigests']
# Exactly the normalization used to compare the root's separate sixteen-command receipt.
for x,y in zip(r['mapped'],e['root16Normalized']):
 for field in ['original','command','mapped','printed']:
  z=x[field];assert [z['exit'],z['stdout'].strip(),z['stderr'].strip()]==y[field]
lean=[x for x in r['mapped']if x['editor']=='lean878'and x['operation']=='set']
cpp=[x for x in r['mapped']if x['editor']=='upstream'and x['operation']=='set']
assert [x['mapped']['stdout'].strip()=='29 /new' for x in lean]==[False,False,False,True]
assert [x['mapped']['stdout'].strip()=='29 /new' for x in cpp]==[True,True,False,True]
for x in r['cases']:
 if x['case']in ['runtime-live','page-shadow','aligned-shadow']and x['variant'].startswith('force'):
  assert 'nameIndex=29 'in x['sourceObservation']['native']['stdout']
  assert 'nameIndex=14 'in x['output']['native']['stdout']
 if x['case']=='owners':
  assert 'nameIndex=29 'in x['output']['native']['stdout']
  b=x['sourceObservation'];o=x['output']
  assert [t for t,v in b['nonpath']]==[t for t,v in o['nonpath']]
  assert b['nonpathStrings']==o['nonpathStrings'] and o['runtime']==o['section']
client=a.report.parent/'path'
if client.exists():assert hashlib.sha256(client.read_bytes()).hexdigest()==e['mappedClientSha']
print(json.dumps(dict(result='PASS',primary=45,mapped=16,reverseOriginal=2,ownersRepeat=3,
                     reportSha=hashlib.sha256(a.report.read_bytes()).hexdigest())))
