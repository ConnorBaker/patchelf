"""Check the producer-result theorem against the exact production-bind OLD donor."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

p = argparse.ArgumentParser(description=__doc__)
for name in ['sdk', 'sources', 'base', 'old', 'parent']:
    p.add_argument('--'+name, required=True, type=Path)
p.add_argument('--fixtures', type=Path, nargs='*', default=[])
p.add_argument('--capture', action='store_true')
a = p.parse_args()
here = Path(__file__).resolve().parent
sdk = a.sdk.resolve() / 'bin'
sources = a.sources.resolve()
pins = json.loads(gzip.decompress(a.parent.read_bytes()))['old']
mods = ['RoleSelectors', 'FittedRoleKeys', 'ActualSelectorPair', 'SelectorCases']
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def rel(mod, ext):
    return Path(*mod.split('.')).with_suffix(ext)
def closure(roots):
    active = set()
    def walk(m):
        if m not in active:
            active.add(m)
            for k in pins[m]['direct']:
                walk(k)
    for m in roots:
        walk(m)
    return active
with TemporaryDirectory() as tmp:
    dst = Path(tmp)
    order = [dst, a.old.resolve(), a.base.resolve()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,order)), PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    def run(cmd, **kw):
        return subprocess.run(cmd, check=True, cwd=dst, env=env, **kw)
    def artifact(m):
        return next(d/rel(m,'.olean') for d in order if (d/rel(m,'.olean')).is_file())
    def source(m):
        return (here if m in mods else sources)/rel(m,'.lean')
    for m in mods:
        q = source(m)
        run([sdk/'lean', '-DwarningAsError=true','-R',here,'-o',dst/(m+'.olean'),q])
        deps = run([sdk/'lean','--deps',q], text=True, capture_output=True).stdout.splitlines()
        edges = {}
        for path in map(Path, deps):
            if path.is_relative_to(sdk.parent): continue
            d = next(d for d in order if path.is_relative_to(d))
            k = '.'.join(path.relative_to(d).with_suffix('').parts)
            assert digest(path) == pins[k]['olean'], (m,k)
            edges[k] = digest(path)
        pins[m] = dict(source=digest(q), olean=digest(artifact(m)), direct=edges)
    for m in closure(mods):
        node = pins[m]
        assert digest(source(m)) == node['source'] and digest(artifact(m)) == node['olean'],m
        for k,h in node['direct'].items():
            assert digest(artifact(k)) == h,(m,k)
    run([sdk/'leanchecker','ActualSelectorPair'])
    def cost(roots):
        names = closure(roots)
        return {'modules':len(names),'physical':sum(len(source(n).read_bytes().splitlines()) for n in names),
                'bindings':sum(len(pins[n]['direct']) for n in names)}
    groups = [['CacheModePair'], ['ActualSelectorPair'], ['SelectorCases'], ['CacheModeQualified'],
              ['ActualSelectorPair','CacheModeQualified']]
    result = {'fresh':{m:pins[m] for m in mods}, 'cost':{'+'.join(g):cost(g) for g in groups}}
    if a.capture:
        (here/'result.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    else:
        assert result == json.loads((here/'result.json').read_text())
    if a.fixtures:
        run([sdk/'lean','--run',source('SelectorCases'),*map(Path.resolve,a.fixtures)])
