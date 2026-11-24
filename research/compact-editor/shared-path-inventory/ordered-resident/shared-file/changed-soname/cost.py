"""Count only project modules and the package material actually present in the pinned editor."""
from pathlib import Path
import json,re,subprocess as sp,sys
repo=Path(sys.argv[1]);rev='ab3ab3199570756a0223769d25ebb133b0980b8c'
modules={}
for name in sp.check_output(['git','-C',repo,'ls-tree','-r','--name-only',rev,'editor']).decode().splitlines():
    p=Path(name)
    if p.suffix=='.lean' and p.name!='lakefile.lean':
        base=Path('editor/proofs') if p.is_relative_to('editor/proofs') else Path('editor')
        modules['.'.join(p.relative_to(base).with_suffix('').parts)]=p
if Path('editor/proofs/SonameFile.lean').exists(): modules['SonameFile']=Path('editor/proofs/SonameFile.lean')
def project(roots):
    seen=set()
    def visit(m):
        if m not in modules or m in seen:return
        seen.add(m)
        for child in re.findall(r'^import ([A-Za-z0-9_.]+)',modules[m].read_text(),re.M):visit(child)
    for m in roots:visit(m)
    return {m:len(modules[m].read_text().splitlines()) for m in sorted(seen)}
graph=project(['Audit']);graph.pop('Audit')
support=['editor/proofs/'+n for n in ['Audit.lean','check','lakefile.toml','lake-manifest.json']]
count=lambda p:len(Path(p).read_text().splitlines())
sups={p:count(p) for p in support}
j=dict(ordinary=sum(project(['Main']).values()),proof=graph,reachable=sum(graph.values()),support=sups,cpp=count('editor/Editor/output.cpp'),lake=count('editor/lakefile.lean'))
j['direct_total']=j['reachable']+j['cpp']+j['lake']+sum(sups.values())
print(j['ordinary'],j['reachable'],sups,j['direct_total'])
Path('costs.json').write_text(json.dumps(j,indent=2)+'\n')
