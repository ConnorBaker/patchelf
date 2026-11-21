#!/usr/bin/env python3
"""Verify the already-built canonical public cone; does not rebuild or run a native editor."""
import argparse, gzip, hashlib, json
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--research',type=Path,required=True)
p.add_argument('--product-sources',type=Path,required=True)
p.add_argument('--product-library',type=Path,required=True)
a=p.parse_args()
packet=Path(__file__).resolve().parent.parent
d=json.loads(gzip.decompress((packet/'bindings.json.gz').read_bytes()))
seen=set()
def visit(n):
    if n in seen:return
    seen.add(n)
    for dep in d[n]['direct']:visit(dep)
visit('PublicFile')
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
for n in sorted(seen):
    project=n.startswith('Patchelf.')
    src=(a.product_sources/n.replace('.','/')).with_suffix('.lean') if project else a.research/(n+'.lean')
    obj=(a.product_library/n.replace('.','/')).with_suffix('.olean') if project else a.research/(n+'.olean')
    assert sha(src)==d[n]['source'],('source',n)
    assert sha(obj)==d[n]['artifact'],('artifact',n)
    assert len(src.read_bytes().splitlines())==d[n]['physical'],('lines',n)
    for dep,digest in d[n]['direct'].items():assert d[dep]['artifact']==digest,('edge',n,dep)
print(json.dumps({'root':'PublicFile','modules':len(seen),'physical':sum(d[n]['physical'] for n in seen),'direct':sum(len(d[n]['direct']) for n in seen),'sourceAndArtifactHashes':'PASS','cataloguedDirectBindings':'PASS'},sort_keys=True))
