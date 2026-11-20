"""Re-read actual project compiler imports and emitted facets for the compared public roots."""
import argparse,concurrent.futures,functools,gzip,hashlib,json,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ('sdk','stage','product','baseline','out'):p.add_argument('--'+k,required=True,type=lambda x:Path(x).resolve())
a=p.parse_args();lib=a.stage/'olean';prod=a.product
cli=prod/'.lake/packages/Cli';sdk=a.sdk
libs=[lib,prod/'.lake/build/lib/lean',cli/'.lake/build/lib/lean']
env=os.environ|{'LEAN_PATH':os.pathsep.join(map(str,libs))}
base=json.loads(gzip.decompress(a.baseline.read_bytes()))['nodes'];rows={}
sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
def node(m):
    if (a.stage/'src'/(m+'.lean')).exists():s=a.stage/'src'/(m+'.lean');owner='research'
    elif (prod/(m+'.lean')).exists():s=prod/(m+'.lean');owner='production'
    else:s=cli/(m+'.lean');owner='Cli'
    raw=subprocess.check_output([sdk/'bin/lean','--deps',s],env=env,text=True).splitlines()
    order=[]
    for key in map(Path,raw):
        if key.is_relative_to(sdk/'lib/lean'):order.append(('SDK',str(key.relative_to(sdk/'lib/lean'))))
        else:
            loc=next(l for l in libs if key.is_relative_to(l))
            order.append(('project',str(key.relative_to(loc).with_suffix(''))))
    obj=next(l for l in libs if (l/(m+'.olean')).exists())
    facets={x:sha(obj/(m+x))for x in ('.olean','.olean.private','.olean.server','.ir') if (obj/(m+x)).exists()}
    lines=s.read_bytes().splitlines()
    return dict(owner=owner,source=sha(s),facets=facets,compiler_order=order,imports=[v for k,v in order if k=='project'],
                physical=len(lines),nonblank=sum(bool(x.strip())for x in lines))
roots=['Patchelf/Main','Patchelf/Elf/PrintedRunpath','OriginalNativeSet','NativeBoth','PublicWitness','PrintedPathIO','PrintedPublication','PrintedWitness']
todo=set(roots)
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    while todo:
        ordered=sorted(todo);rows.update(zip(ordered,pool.map(node,ordered)))
        todo={k for m in ordered for k in rows[m]['imports']}-rows.keys()
@functools.cache
def closure(m):return {m}.union(*(closure(x) for x in rows[m]['imports']))
groups={m:closure(m)for m in roots}|{'union':set(rows)}
cost={}
for label,group in groups.items():
    cost[label]={k:[len(part),sum(rows[m]['physical'] for m in part),sum(rows[m]['nonblank']for m in part)]
                 for k in ('research','production','Cli') for part in [[m for m in group if rows[m]['owner']==k]]}
changed=[];retained=[]
for m,r in rows.items():
    if r['owner']!='research':continue
    if all(t in base and all(rows[t][k]==base[t][k] for k in ('owner','source','facets','imports'))for t in closure(m)):retained.append(m)
    else:changed.append(m)
report=dict(compiler=sha(sdk/'bin/lean'),roots=roots,cost=cost,transitive=sum(len(closure(m))-1 for m in rows),
    direct=sum(len(r['imports']) for r in rows.values()),retained_research=sorted(retained),changed_or_added_research=sorted(changed),
    baseline=sha(a.baseline),nodes=rows)
a.out.write_bytes(gzip.compress(json.dumps(report,sort_keys=True).encode(),mtime=0))
print(json.dumps({k:v for k,v in report.items() if k!='nodes'},indent=2))
