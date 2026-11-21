"""Rebuild direct, original-reader, or joint cached-public reverse on a verified baseline."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp

ap=argparse.ArgumentParser(description=__doc__)
for k in ('lean','out','fixture','native'): ap.add_argument('--'+k,type=Path,required=True)
ap.add_argument('--lib',type=Path,action='append',required=True,help='378-node compiled parent roots in order')
ap.add_argument('--src',type=Path,action='append',required=True,help='Parent source roots')
ap.add_argument('--variant',choices=['cleanup','pair','joint'],default='joint')
a=ap.parse_args(); p=Path(__file__).resolve().parent; b=a.out.resolve(); b.mkdir()
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
ledger=json.load(gzip.open(p/'results/manifest.json.gz'))
source=ledger[a.variant]; old=ledger['baseline']
roots = [b, *(r.resolve() for r in a.lib)]
env={**os.environ,'PATH':str(a.lean.parent)+os.pathsep+os.environ['PATH'],
     'LEAN_PATH':os.pathsep.join(map(str,roots))}
def find(n,suffix,roots):
    rel=Path(*n.split('.')).with_suffix(suffix)
    return next(r/rel for r in roots if (r/rel).is_file())
dirty=set()
if a.variant!='pair':dirty.update(('FixedCleanup','CacheModePlan'))
if a.variant!='cleanup':dirty.add('CacheModePair')
for n in ['CacheModeCommand','CacheModeQualified','CacheModeUseful','CacheModeWitness']:dirty.add(n)
for n,r in source.items():
    if n not in dirty:
        artifact=find(n,'.olean',a.lib)
        assert sha(artifact)==r['olean'],(n,artifact)
done=set()
def build(n):
    if n in done or n not in dirty:return
    for k in source[n]['direct']:build(k)
    src_path=find(n,'.lean',[p/'source']+a.src) if n in ('FixedCleanup','CacheModePlan','CacheModePair') else find(n,'.lean',a.src)
    assert sha(src_path)==source[n]['source'],(n,src_path)
    sp.run([a.lean,'-DwarningAsError=true','-R',src_path.parent,'-o',b/(n+'.olean'),src_path],env=env,check=True)
    done.add(n)
for n in sorted(dirty): build(n)
# Check what Lean actually resolves, including imports inherited from an older build.
def audit(item):
    name, row = item
    rel = Path(*name.split('.')).with_suffix('.lean')
    src_path = next((candidate for root in [p/'source', *a.src]
                     if (candidate := root/rel).is_file() and sha(candidate) == row['source']), None)
    assert src_path is not None, (name, 'missing pinned source')
    artifact = find(name, '.olean', roots)
    assert sha(artifact) == row['olean'], (name, artifact)
    bindings = {}
    for filename in sp.check_output([a.lean, '--deps', src_path], env=env, text=True).splitlines():
        dependency = Path(os.path.abspath(filename))
        for root in roots:
            if dependency.is_relative_to(root):
                key = '.'.join(dependency.relative_to(root).with_suffix('').parts)
                bindings[key] = sha(dependency)
                break
    assert bindings == row['direct'], (name, bindings.keys() ^ row['direct'].keys())
    return len(bindings)

with ThreadPoolExecutor(4) as pool:
    count = sum(pool.map(audit, source.items()))
print(f'{len(source)} source/artifact pairs and {count} direct project bindings verified.', flush=True)
for root in ['CacheModeUseful', 'CacheModeWitness']:
    sp.run([a.lean.parent/'leanchecker', root], env=env, check=True)
assert sha(a.fixture)=='427920e1e8715921838218634e6cc5ad72d67b2af5e9e6962211f3b3c21b29a7'
assert sha(a.native)=='3c28a4889355e318c6c6ce2c9ed8bd245cb71192e475d34278cb7f28d50fa3da'
for mode in ('plain','force'):
 for text in ('.','$O'):
    target=b/f'{mode}-{ord(text[0])}.ordinary'; actual=b/'qualified'; req=b/'request';req.write_bytes(text.encode())
    sp.run([a.native,*(['--force-rpath'] if mode=='force' else []),'--set-rpath',text,'--output',target,a.fixture],check=True)
    r=sp.run([a.lean,'--run',p/'comparison/CompareWitness.lean',mode,a.fixture,req,'dst',actual],env=env, capture_output=True, text=True)
    if text=='$O' and a.variant=='pair':
     assert r.returncode == 1 and r.stderr.strip() == 'uncaught exception: cache or fitting resources unavailable', r.stderr
     assert not actual.exists()
    else: assert r.returncode==0 and actual.read_bytes()==target.read_bytes(), r.stderr
    actual.unlink(missing_ok=True)
assert sha(a.fixture)=='427920e1e8715921838218634e6cc5ad72d67b2af5e9e6962211f3b3c21b29a7'
