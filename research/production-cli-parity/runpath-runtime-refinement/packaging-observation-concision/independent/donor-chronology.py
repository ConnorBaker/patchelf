from functools import cache
from pathlib import Path
import collections,gzip,hashlib,json,re,sys
import argparse
ap=argparse.ArgumentParser(description="Retrospective donor artifact and source chronology of the two original build stages.")
for k in ("final-build","first-build","base-catalogue","edits","out"):
    ap.add_argument("--"+k,type=Path,required=True)
args=ap.parse_args()
i=args.final_build;d=args.first_build;base=json.loads(gzip.decompress(args.base_catalogue.read_bytes()))
m=json.loads((i/'record.json').read_text())['catalog'];first=dict(json.loads((d/'build-report.json').read_text())['ledger'])
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
@cache
def info(folder,n,ext):
    f=folder/(n+ext);return sha(f),f.stat().st_mtime_ns
@cache
def ancestry(n):return {n}.union(*(ancestry(k) for k in m[n]['direct']))
ed=json.loads(args.edits.read_text())
bad=[];oldtime=collections.Counter();unique=collections.defaultdict(set)
for n,r in m.items():
    a=i/'imports';s=i/'source';src=(i/'source'/(n+'.lean')).read_text()
    assert set(m)&set(re.findall(r'^import\s+([\w.]+)',src,re.M))==r['direct'].keys(),n
    assert sha(i/'source'/(n+'.lean'))==r['src']==(ed[n]['after'] if n in ed else base[n]['source']),n
    assert sha(i/'imports'/(n+'.olean'))==r['artifact'],n
    for k,h in r['direct'].items():assert h==m[k]['artifact']
    if r['way']=='first-build':
        a=d/'imports';s=d/'source'
        assert first[n]=='compiled',n
    if r['way']=='baseline':
        for k in ancestry(n):
            assert m[k]['artifact']==base[k]['artifact'] and m[k]['src']==base[k]['source'] and set(m[k]['direct'])==set(base[k]['deps']),(n,k)
        continue
    t=info(a,n,'.olean')[1]
    for k in ancestry(n):
        h,ta=info(a,k,'.olean');v,ts=info(s,k,'.lean')
        if h!=m[k]['artifact'] or v!=m[k]['src']:bad.append((n,k,'identity'));unique['identity'].add(k)
        if ts>t:bad.append((n,k,'source-time'));unique['source-time'].add(k)
        if ta>t:bad.append((n,k,'artifact-time'));unique['artifact-time'].add(k)
        oldtime[r['way']]+=1
    assert info(a,n,'.olean')[0]==r['artifact']
seeds=set.union(*unique.values()) if unique else set()
dirty={n for n in m if ancestry(n)&seeds}; actual=set(n for n,k,c in bad)
print('seed',sorted(seeds),'temporary ancestry inversions',len(bad),'source-reverse',len(dirty),'actually stale w.r.t. times/identities',len(actual))
print('reasons',collections.Counter(c for n,k,c in bad),'checks',oldtime)
args.out.write_text(json.dumps(dict(roots=sorted(seeds),dirty=sorted(dirty),inversions=sorted(bad)),indent=1))
