import os,sys,json,hashlib,subprocess
from pathlib import Path
root,targets,out=map(Path,sys.argv[1:])
out.mkdir()
def read(paths,label):
 raw=subprocess.check_output([os.environ['ELF_LEAN'],'--run',Path(__file__).with_name('Observe.lean'),*paths],text=True)
 (out/(label+'.jsonl')).write_text(raw)
 return [json.loads(l)['observation'] for l in raw.splitlines()]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check(a,b):
 assert a['linkedRows']==a['runtimeRows'] and b['linkedRows']==b['runtimeRows']
 assert b['runtimeRows']==[r for r in a['runtimeRows'] if r[0] not in (15,29)]
 assert b['linkedRefs']==b['runtimeRefs']==[] and a['linkedRefs']==a['runtimeRefs']==[[29,list(b'/old')]]
 assert a['print']==list(b'/old') and b['print']==[]
 assert b['opaque']==a['opaque'] and b['linkedDynNames']==a['linkedDynNames'] and b['staticSymbolRecords']==a['staticSymbolRecords']
 dar,db=b['linkedDynamic'],b['linkedGot']
 assert dar[::2]==a['linkedDynamic'][::2] and dar[1]!=a['linkedDynamic'][1]
 assert db[0]==a['linkedGot'][0] and db[1]!=a['linkedGot'][1] and db[2:]==a['linkedGot'][2:]
 worlds={}
 for x,y in zip(a['worlds'],b['worlds']):
  assert x['page']==y['page'] and y['rows']==b['runtimeRows']
  for k in ['dynamicVA','phoff','gotWords','symbols','sysvCounts','symbolRecords','objects']:
   assert x[k]==y[k],(k,x[k],y[k])
  assert x['dynamicOffset']==a['linkedDynamic'][1] and y['dynamicOffset']==dar[1]
  assert x['gotOffset']==a['linkedGot'][1] and y['gotOffset']==db[1]
  assert x['mappedOpaque'][0][:1]==y['mappedOpaque'][0][:1] and x['mappedOpaque'][0][1][0]==y['mappedOpaque'][0][1][0]==dar[0]
  worlds[x['page']]=[x['mappedOpaque'][0][1][1],y['mappedOpaque'][0][1][1]]
 return dict(dynamic=[a['linkedDynamic'],dar],got=[a['linkedGot'],db],linkedAndMappedRows=b['runtimeRows'],
  symbolNames=[None if n is None else bytes(n).decode('ascii') for n in b['linkedDynNames']],
  opaqueFile=b['opaque'],opaqueMappedSourceTarget=worlds,staticCount=len(b['staticSymbolRecords'] or [])//24)
cases=[f'{a}-{b}' for a in ('match','adjacent') for b in ('symbols','stripped')]
sources=[root/(c+'.guarded.so') for c in cases]
source=read(sources,'original')
results={}
for page in ('4096','16384','65536'):
 files=[targets/page/(c+'.so') for c in cases]
 result=read(files,page)
 for name,s,f,a,b in zip(cases,sources,files,source,result):
  results[page+'/'+name]=dict(srcHash=sha(s),outHash=sha(f),**check(a,b))
(out/'summary.json').write_text(json.dumps(results,indent=2)+'\n')
