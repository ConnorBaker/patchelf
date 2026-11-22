"""Read the complete source, facet and compiler-import graph using Lean's own resolver."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

PRODUCT=('Patchelf.','Cli.')
VARIANTS={
 'class':(['proof'],['ClassPublic','NoClassEffect','ClassWitness','LogCase']),
 'structural':(['struct','proof'],['ChoiceValidity','ClassPublic','NoClassEffect','ClassWitness','OriginalCase']),
 'trailer':(['trailer','struct','proof'],['ChoiceValidity']),
 'stored':(['stored','proof'],['StoredOriginal','FirstCandidate','EncodedValidity','ValidatedFirst','ValidityCases','ProfileCases']),
 'inlineWire':(['inline','struct','stored','proof'],['ChoiceValidity']),
 'inlineEncoded':(['inline','struct','stored','proof'],['EncodedValidity']),
}
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def source_path(name):
    return Path(*name.split('.')).with_suffix('.lean')
def closure(graph,roots):
    nodes=set()
    def visit(n):
        if n in nodes:return
        nodes.add(n)
        for k in graph[n]['direct']:visit(k)
    for n in roots:visit(n)
    return nodes
def size(graph,roots):
    nodes=closure(graph,roots)
    return {'modules':len(nodes),'physical':sum(graph[n]['physical'] for n in nodes),
            'edges':sum(len(set(graph[n]['direct'])) for n in nodes),
            'research':sum(not n.startswith(PRODUCT) for n in nodes),
            'researchLines':sum(graph[n]['physical'] for n in nodes if not n.startswith(PRODUCT))}
def graph(t,sdk,layers,roots,known):
    layers=[t/k for k in layers]+[t/'lib']
    env=os.environ | {'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':os.pathsep.join(map(str,layers))}
    records={}
    def visit(n):
        if n in records:return
        f=source_path(n);home=next(h for h in layers if (h/f).is_file() and (h/f.with_suffix('.olean')).is_file())
        src=home/f
        cache=(n,sha(src),sha(src.with_suffix('.olean')))
        if cache in known:rec=known[cache]
        else:
            deps=[]
            for line in subprocess.check_output([sdk/'lean','--deps',f],cwd=home,env=env,text=True).splitlines():
                path=Path(line)
                if path.is_relative_to(sdk.parent):continue
                tier=next(h for h in layers if path.is_relative_to(h))
                assert path.is_file()
                deps.append('.'.join(path.relative_to(tier).with_suffix('').parts))
            rec={'sourceSHA':cache[1],'facets':{e:sha(src.with_suffix(e)) for e in ['.olean','.olean.server','.olean.private','.ir'] if src.with_suffix(e).is_file()},
                 'direct':deps,'physical':len(src.read_bytes().splitlines())}
            known[cache]=rec
        records[n]=rec | {'tier':home.name}
        for k in rec['direct']:visit(k)
    for n in roots:visit(n)
    return records
def observe(t,sdk,destination):
    known={};result={};graphs={}
    for mode,(layers,roots) in VARIANTS.items():
        g=graph(t,sdk,layers,roots,known);graphs[mode]=g
        result[mode]={n:size(g,[n]) for n in roots} | {'joint':size(g,roots)}
    catalog={};slices={}
    for mode,g in graphs.items():
        slices[mode]={}
        for n,rec in g.items():
            tier=rec['tier'];key=tier+'/'+n
            body={k:v for k,v in rec.items() if k!='tier'}
            assert key not in catalog or catalog[key]==body
            catalog[key]=body;slices[mode][n]=tier
    (destination/'bindings.json.gz').write_bytes(gzip.compress(json.dumps({'records':catalog,'sources':slices},sort_keys=True).encode(),mtime=0))
    (destination/'cost.json').write_text(json.dumps(result,indent=2)+'\n')
    return result
