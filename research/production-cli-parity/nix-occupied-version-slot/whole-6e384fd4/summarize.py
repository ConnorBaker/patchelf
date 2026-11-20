from pathlib import Path
import json
import struct
import sys
w=Path(sys.argv[1])
profiles={}
for p in sys.argv[2:]:
 src=json.loads((w/p/'observations.json').read_text()); res={}
 for name,z in src.items():
  def meanings(o):
   return [[r['kind'],r['payload']] for r in o['notes']]
  def logical(o):
   reads=[]
   for r in o['notes']:
    if r['kind']!='0x4': continue
    raw=bytes.fromhex(r['payload']); i=0
    while i+12<=len(raw):
     size,desc,kind=struct.unpack_from('<III',raw,i)
     a=i+12;e=a+size;d=(e+3)//4*4
     if d+desc>len(raw): break
     reads.append((raw[a:e].hex(),kind,raw[d:d+desc].hex()))
     i=(d+desc+3)//4*4
   return reads
  def show(x):
   g=x['guest']
   return [g['rc'],g['out'].strip(),x['loader']['rc'],x['loader']['err'].strip()]
  rr={}
  for cmd,e in z['commands'].items():
   v={'publication':e['status']['rc'],'stdout':e['status']['out'],'exists':e['exists']}
   if e.get('obs'):
    o=e['obs'];v.update(guest=show(o),path=o['path']['out'].rstrip()==e['request'],programRecords=meanings(o)==meanings(z['source']),logicalNotes=logical(o)==logical(z['source']))
    a=e['after']
    if a.get('obs'):v.update(postStrip=show(a['obs']),strippedRecords=meanings(a['obs'])==meanings(z['sourceStrip']['obs']))
   else:v.update(error=e['status']['err'])
   rr[cmd]=v
  res[name]={'source':show(z['source']),'sourceStrip':show(z['sourceStrip']['obs']),'commands':rr}
 profiles[p]=res
(w/'controls-summary.json').write_text(json.dumps(profiles,indent=2)+'\n')
for l,v in profiles.items():
 for n,x in v.items():
  q=x['commands']['plain-grow']
  print(l,n,'original',x['source'][:2],'/ strip',x['sourceStrip'][:2],'=>',q.get('guest',q['publication']),q.get('postStrip',''),q.get('programRecords',''))
