from pathlib import Path
import json,gzip,sys
d=Path(sys.argv[1]);read=lambda p:json.loads(gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes())
old=lambda n:read(d/'f400'/(n+'.json.gz'));new=lambda n:read(d/(n+'.json'))
s=read(d/'results.json.gz');prev=old('results')
for k in ['officialStatus','local','ELF','localScripts','compiledHelloSHA','property','literalScriptSHA']:assert s[k]==prev[k],k
assert not s['fixtureDelta']
for x,y in zip(old('modes'),new('modes'),strict=True):
 for k in ['source','tool','op','input','output','rc','guest','tables','countedPayload']:assert x.get(k)==y.get(k)
for x,y in zip(old('companions'),new('companions'),strict=True):assert x['observed']['candidate']==y['observed']['candidate']
for k,x in old('new-split').items():
 y=new('new-split')[k]
 for f in ['sha','process','mode','result','changed','repeat']:assert x['candidate'].get(f)==y['candidate'].get(f)
for kind,x in old('ordered').items():
 y=new('ordered')[kind]
 assert x['source']==y['source'] and x['roles']==y['roles']
 for a,b in zip(x['candidate'],y['candidate'],strict=True):
  for f in ['input','output','roles','tag','proc']:assert a.get(f)==b.get(f)
olds=old('cache');ns=new('cache');assert olds['input']==ns['input']
for k in ['real','recognized']:
 for a,b in zip(olds[k],ns[k],strict=True):
  for f in ['process','output','source','identity','sentinel']:assert a.get(f)==b.get(f)
n=new('native-names');assert len(n)==96
assert all(len(r['readback'])==11 and all(v['exactRoleGoal'] and v['extentFits'] for v in r['readback'].values()) for r in n if r['writer']=='candidate')
print('All paired suite, mode and operation checks passed')
