from paired import *
from collections import Counter
parent=r/'research/production-cli-parity/add-rpath-composition/role-transfer/common-index/public/normal-native-b606a959d'
old=load(parent/'main.json.gz');new=load(d/'main.json.gz')
before='/tmp/native-add-role-6wFVpLTy';after=str(d)
baseline=json.loads(json.dumps(old).replace(before,after))
edits=[]
def compare(a,b,path):
 if a==b:return
 if isinstance(a,dict) and isinstance(b,dict) and set(a)==set(b):
  for k in sorted(a):compare(a[k],b[k],path+[k])
 else:edits.append([path,b])
compare(baseline,new,[])
for path,val in edits:
 node=baseline
 for key in path[:-1]:node=node[key]
 node[path[-1]]=val
assert baseline==new
put('main-delta.json.gz',{'base':'4ee84979218ac23d5343a57a79d43478dda6264c','baseCompressedHash':suite.digest(parent/'main.json.gz'),'sourcePrefixSubstitution':[before,after],'assignments':edits,'fullCanonicalSHA':h(json.dumps(new,sort_keys=True).encode()),'observedCompressedSHA':suite.digest(d/'main.json.gz')})
def trim(x,drop=()):
 if isinstance(x,list):return [trim(v,drop) for v in x]
 if isinstance(x,dict):return {k:trim(v,drop) for k,v in x.items() if k not in drop}
 return x
summary={}
for name,omit in [('suite.json.gz',('native',)),('ordinary.json.gz',()),('cwd.json.gz',()),('role-outputs.json.gz',()),('installed.json.gz',('seconds',)),('installed-loads.json.gz',()),('installed-loader-all.json.gz',())]:
 a=load(parent/name);b=load(o/name);aa=trim(a,omit);bb=trim(b,omit);identity=[]
 if name=='installed-loader-all.json.gz':
  import re
  for image in (aa,bb):
   report=image['source']['tests']['list']
   report[1]=re.sub(r'0x[0-9a-f]+','0xASLR',report[1]).replace(before,'$STAGE').replace(after,'$STAGE')
  identity=['ASLR and scratch executable path in original --list stdout']
 summary[name]={'normalized':identity,'matched':aa==bb,'omitted':omit,'previousCanonicalSHA':h(json.dumps(aa,sort_keys=True).encode()),'actualCanonicalSHA':h(json.dumps(bb,sort_keys=True).encode())}
 if aa!=bb:
  if isinstance(aa,dict):print(name,'changed',[(k,str(aa[k])[:60]) for k in aa if aa[k]!=bb[k]])
assert all(v['matched'] for v in summary.values())
put('comparisons.json',summary)
print(new['cost'],len(edits),str(new['native'])[:160])
