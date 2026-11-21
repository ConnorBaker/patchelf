"""Strictly rebuild the object-value and runtime symbol roster proofs, then run the actual readers."""
import argparse
import gzip
import hashlib
import json
import os
import runpy
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

here = Path(__file__).resolve().parent
packet = json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
expected = json.loads((here/'results.json').read_text())
extra = ['ZeroFill','ObjectBytes','ObjectRead','JoinedObjects','RuntimeRoster','RosterJoin']
parser = argparse.ArgumentParser(description=__doc__)
for arg in ('sdk','upper','lower'):
    parser.add_argument('--'+arg, type=Path, required=True)
parser.add_argument('--product-source', type=Path)
parser.add_argument('--cases', nargs='*', choices=expected['images'], default=list(expected['images']))
parser.add_argument('--declared-roster',choices=['geometry','factored'])
args = parser.parse_args()
sdk, upper, lower = (x.resolve() for x in (args.sdk,args.upper,args.lower))
product = (args.product_source or lower).resolve()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

with tempfile.TemporaryDirectory(prefix='object-slice-') as directory:
    d = Path(directory)
    env = os.environ | {'PATH':str(sdk)+os.pathsep+os.environ['PATH'], 'LEAN_PATH':os.pathsep.join(map(str,(d,upper,lower)))}
    def run(cmd, **kwargs):
        return subprocess.run(cmd,cwd=d,env=env,check=True,**kwargs)
    dependencies = {}
    for n, r in packet.items():
        base = d if n in extra else lower if n.startswith('Patchelf.') else upper
        path = base.joinpath(*n.split('.'))
        dependencies[path.with_suffix('.olean')] = n
        if n not in extra:
            src = (product if n.startswith('Patchelf.') else upper).joinpath(*n.split('.')).with_suffix('.lean')
            assert sha(src) == r['sourceSHA'], (n,src)
            for ext, fingerprint in r['facets'].items():
                assert sha(path.with_suffix(ext)) == fingerprint, (n,ext)
    for n in extra:
        source = (here.parent.parent/'zstd/zero-fill' if n=='ZeroFill' else here)/(n+'.lean')
        assert sha(source) == packet[n]['sourceSHA'], source
        shutil.copyfile(source,d/source.name)
        run([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',source.name])
        assert sha(d/(n+'.olean')) == packet[n]['facets']['.olean'], n
        named = run([sdk/'lean','--deps',source.name],capture_output=True,text=True).stdout.splitlines()
        assert sorted(dependencies[Path(x)] for x in named if not Path(x).is_relative_to(sdk.parent)) == packet[n]['direct'], n
    for n in ('JoinedObjects','RosterJoin'):
        run([sdk/'leanchecker',n])
    for n in ('Reference','ObjectCases','OriginCases'):
        shutil.copyfile(here/(n+'.lean'),d/(n+'.lean'))
    if args.declared_roster:
        study = here/'declared-roster'
        supplement = runpy.run_path(str(study/'binding.py'))
        supplement['bind'](study,args.declared_roster,d,upper,lower,product,packet,extra,sdk,run)
    for n in ('z','zstd','ordered'):
        (d/n).write_bytes(gzip.decompress((here.parent/'native-69805713e/fixtures'/(n+'.gz')).read_bytes()))
    run([sys.executable,here.parent/'mapped-rows/alternate.py','ordered','ordered-equal','ordered-changed'])
    run([sys.executable,here/'nonzero.py'])
    for n in args.cases:
        src, out = expected['images'][n]
        assert sha(d/n) == src, n
        run([sdk/'lean','--run','Reference.lean',n])
        assert sha(d/(n+'.reference')) == out, n
        start = time.monotonic()
        result = run([sdk/'lean','--run','ObjectCases.lean',n],capture_output=True,text=True)
        assert expected['logs'][n] == result.stdout.strip(), (n,result.stdout)
        print(f'{n} {time.monotonic()-start:.2f}s {result.stdout.strip()}',flush=True)
        if n in ('nonzero','ordered-equal'):
            run([sdk/'lean','--run','OriginCases.lean',n])
        if args.declared_roster and n=='zstd':
            supplement['added_object'](study,d,sdk,run)
        if args.declared_roster and n=='z':
            supplement['zero_object'](study,args.declared_roster,d,sdk,run)
            supplement['structured_context'](study,d,sdk,run)
