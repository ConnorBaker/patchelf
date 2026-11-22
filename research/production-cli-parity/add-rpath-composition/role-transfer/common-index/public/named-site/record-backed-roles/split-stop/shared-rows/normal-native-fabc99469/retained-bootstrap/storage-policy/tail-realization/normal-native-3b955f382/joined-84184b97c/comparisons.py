from paired import *
p=next(r.glob('research/**/normal-native-3b955f382/source.json')).parent
def fix(x):
 if isinstance(x,dict):return {k:fix(v) for k,v in x.items() if k!='seconds'}
 if isinstance(x,list):return list(map(fix,x))
 return x
def digest(x):return h(json.dumps(x,sort_keys=True).encode())
q={}
for name in ('installed.json.gz','installed-loads.json.gz','nix.json.gz','grid.json.gz'):
 x=load(o/name);a=load(p/name)
 if name in ('nix.json.gz','grid.json.gz'):
  if name=='nix.json.gz':x,a=x['candidate'],a['candidate']
  else:x,a=({k:v['outputs']['candidate'] for k,v in t.items()}for t in [x,a])
 assert fix(x)==fix(a),name
 q[name]={'candidateEffectiveRecords':len(x),'previousAndCurrentSHA':digest(fix(x)),'omits':'wall seconds' if name=='installed.json.gz' else ''}
base=load(p/'suite.json.gz');actual=load(o/'suite.json.gz')
assert all(v==actual[k]for k,v in base.items()if k!='native')
q['suite']={'official':74,'local':91,'property':actual['property'],'allFieldsExceptEditorMatched':True}
s=load(o/'cuts.json.gz');assert all(v['outcomes']['candidate']==v['outcomes']['previous']for v in s.values())
q['cuts']={'actualNativePairEquals':len(s),'canonicalSHA':digest(s)}
x=load(o/'printed.json.gz');assert all(v['outcomes']['candidate']==v['outcomes']['previous']for v in x.values())
q['prints']={'actualNativePairEquals':len(x),'canonicalSHA':digest(x)}
old=load(p/'main.json.gz');new=load(d/'main.json.gz')
q['nativeObjects']={'added':sorted(new['objects'].keys()-old['objects'].keys()),'removed':sorted(old['objects'].keys()-new['objects'].keys()),'changed':sorted(k for k in set(old['objects'])&set(new['objects']) if old['objects'][k]!=new['objects'][k])}
put('comparisons.json',q)
