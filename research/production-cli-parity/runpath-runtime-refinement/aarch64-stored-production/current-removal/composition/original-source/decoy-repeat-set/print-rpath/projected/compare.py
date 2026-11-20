"""Pair the same sources, publishers, native roles and command forms before counting agreements."""
import argparse,collections,gzip,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('baseline','draft','final','special','out'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args()
def load(f):return json.loads(gzip.decompress(f.read_bytes()) if f.suffix=='.gz' else f.read_bytes())
old,early,final,special=[load(x) for x in (a.baseline,a.draft,a.final,a.special)]
z=final['cases'];assert old['cases'].keys()==early['cases'].keys()==z.keys()
for k,r in z.items():
    for side in (old,early):assert all(r[t]==side['cases'][k][t] for t in ('sha','upstream','readelf','native')),k
    assert r['current']==early['cases'][k]['current'],k
for r in special['cases'].values():
    for rows in r['commands'].values():
        base=rows['plain']
        for k,row in rows.items():
            assert (row['rc'],row['stdoutHex'])==(base['rc'],base['stdoutHex']),(k,row)
            if k.endswith('output'): assert row['destination']==('sentinel' if row['rc'] else 'input')
markers={bytes.fromhex(k):v for k,v in final['markers'].items()}
def use(q,reader):
    status,hexout,_=q[reader];code,stdout,libs=q['native']
    if status or code:return 'unavailable'
    text=bytes.fromhex(hexout).removesuffix(b'\n')
    version=markers.get(text,'2.8.4')
    loaded=bytes.fromhex(libs[0]);assert len(libs)==1
    expected=text+b'/libapt-private.so.0.0' if text in markers else b'/lib/aarch64-linux-gnu/libapt-private.so.0.0'
    return 'agree' if stdout=='apt '+version+' (arm64)' and loaded==expected else 'different'
stats={}
for typ,rows,reader in [('744',old['cases'],'current'),('cpp',z,'upstream'),('candidate',z,'current')]:
    stats[typ]=dict(collections.Counter(use(q,reader) for q in rows.values()))
summary={'pairedCases':len(z),'uniqueFileHashes':len(set(q['sha'] for q in z.values())),
 'oldSuccessful':sum(q['current'][0]==0 for q in old['cases'].values()),'candidateSuccessful':sum(q['current'][0]==0 for q in z.values()),
 'changedPrints':sum(q['current']!=old['cases'][k]['current'] for k,q in z.items()),
 'printVersusNativeProvider':stats,'specialCases':len(special['cases']),'specialInvocations':len(special['cases'])*3*5}
a.out.write_text(json.dumps(summary,indent=2)+'\n')
