"""Count exactly which old public roots import Flags; compare current VM and matched normal evidence."""
import gzip,json,sys
from functools import cache
from pathlib import Path
d=Path(sys.argv[1])
rd=lambda f:json.load(gzip.open(d/f))
old,now,prior,native=[rd(f)for f in ['old.gz','package/bindings.json.gz','prior-native.gz','native.gz']]
upper=set(old)-prior['roots'].keys()
@cache
def ancestors(k):
    return frozenset([k]).union(*(ancestors(p)for p in old[k]['direct']))
@cache
def current(k):
    return frozenset([k]).union(*(current(p)for p in now[k]['direct']))
impact=sorted(k for k in old if 'Patchelf.CLI.Flags' in ancestors(k))
missing=sorted(set(old)-now.keys())
assert len(upper)==170 and len(missing)==12 and not set(missing)&set(impact)
lib=ancestors('Patchelf')
assert set(missing)<=lib
assert lib=={'Patchelf'}|set(native['setups']['Patchelf']['imports'])
match=0
for k in lib:
    key='lean/'+k.replace('.','/')+'.lean'
    if not k.startswith('Cli.'):assert prior['sources'][key]==native['sources'][key]
    assert prior['roots'][k]==native['roots'][k]
    assert set(prior['setups'][k]['imports'])==set(native['setups'][k]['imports'])
    for p in prior['setups'][k]['imports'].values():
        for f in p:assert prior['artifacts'][f]==native['artifacts'][f]
for k in set(now)&native['roots'].keys():
    n='lean/'+k.replace('.','/')+'.lean'
    if not k.startswith('Cli.'):assert now[k]['source']==native['sources'][n]
    assert current(k)-{k}==native['setups'][k]['imports'].keys(),k
    if now[k]['artifact']==native['roots'][k]:match+=1
def cost(c,m):
    return [len(c),sum(m[k]['physical']for k in c),sum(m[k]['nonblank']for k in c),sum(len(m[k]['direct'])for k in c)]
roots=['Patchelf.Main','ThreeCommands','GroupMain','PublicFile','Standalone','WidthPublication','CrossedSource','CrossedCommand','PublicFamily','PackageCommands']
result=dict(product=native['revision'],directFlagsConsumers=sorted(k for k in old if 'Patchelf.CLI.Flags'in old[k]['direct']),affectedOld=impact,affectedExternal=sorted(set(impact)&upper),externalSourcesChanged=sorted(k for k in upper if old[k]['source']!=now[k]['source']),externalInterfacesChanged=sorted(k for k in upper if old[k]['artifact']!=now[k]['artifact']),normalSourcesCompared=len(set(now)&native['roots'].keys()),sameNormalOleans=match,old=cost(old,old),actual=cost(now,now),rootCosts={k:[cost(ancestors(k),old),cost(current(k),now)]for k in roots},libraryOnlyMissing=missing,normalLibrarySourceAndInterfaceMatches=len(lib),binary=native['native'])
(d/'package/audit.json').write_text(json.dumps(result,indent=2)+'\n')
print({k:v for k,v in result.items() if k in ['actual','normalSourcesCompared','sameNormalOleans','externalSourcesChanged']})
