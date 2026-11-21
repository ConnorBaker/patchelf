"""Compare the verified product interfaces and external client roster to the direct-mode b61 build."""
import gzip, json, sys
from pathlib import Path

d=Path(sys.argv[1]);load=lambda p:json.load(gzip.open(p))
old=load(d/'previous/bindings.json.gz');now=load(d/'bindings.json.gz')
native=load(sys.argv[2]);product=set(native['roots']);upper=set(now)-product
assert set(now)==set(old)
def cone(k,take):
    if k in take:return
    take.add(k)
    for name in now[k]['direct']:cone(name,take)
rows={}
for name,roots in {'Main':['Patchelf.Main'],'library':['Patchelf'],'three and library':['ThreeCommands','Patchelf'],'all':['ThreeCommands','Patchelf','CrossedCases','PublicWidthCases']}.items():
    c=set()
    for r in roots:cone(r,c)
    rows[name]={}
    for label,roster in [('b61',old),('c326',now)]:
        rows[name][label]=[len(c),sum(roster[k]['physical']for k in c),sum(roster[k]['nonblank']for k in c),sum(len(roster[k]['direct'])for k in c)]
observed={'nativeSHA256':native['native'],'sourcesChanged':sorted(k for k in now if now[k]['source']!=old[k]['source']),'productRoots':len(product),'external':len(upper),'equalPriorDirectProductInterface':sum(now[k]['artifact']==old[k]['artifact']for k in product),'equalPriorDirectExternalInterface':sum(now[k]['artifact']==old[k]['artifact']for k in upper),'equalPriorDirectExternalSource':sum(now[k]['source']==old[k]['source']for k in upper),'checksummedFiles':sum(2+len(r['facets'])for r in now.values()),'measure':rows}
assert observed['sourcesChanged']==['Patchelf.Elf.ClassCacheInvalidation']
print(json.dumps(observed,indent=2))
