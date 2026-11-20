"""Rebuild the measured research consumers using frozen 88cdd4c3 sources and 9459 product."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

arg = argparse.ArgumentParser()
for name in ['sdk', 'product', 'product-imports', 'parent-evidence', 'stage']:
    arg.add_argument('--'+name, type=Path, required=True)
arg.add_argument('--baseline-imports', type=Path)
arg.add_argument('--cli', type=Path)
arg.add_argument('--record', action='store_true', help='Record fresh compiler facets and bindings in stage')
a = arg.parse_args()
here = Path(__file__).resolve().parent
read = lambda f: json.loads(gzip.decompress(f.read_bytes()))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
graph = read(here / 'sources.json.gz')
parent_graph = read(a.parent_evidence / 'sources.json.gz')
texts = read(a.parent_evidence / 'parent-research-sources.json.gz')
for directory in [a.parent_evidence / 'source', here / 'source']:
    texts.update({f.stem: f.read_text() for f in directory.glob('*.lean')})
src, lib = a.stage / 'source', a.stage / 'lib'
a.stage.mkdir(exist_ok=False)
src.mkdir()
lib.mkdir()
env = dict(os.environ, LEAN_PATH=str(lib), PATH=str(a.sdk / 'bin')+':'+os.environ['PATH'])
done = set()
while len(done) < len(graph):
    batch = [k for k,x in graph.items() if k not in done and set(x['direct']) <= done]
    assert batch, set(graph) - done
    for k in batch:
        x = graph[k]
        rel = Path(*k.split('.'))
        file = rel.with_suffix('.lean')
        output = lib / rel
        output.parent.mkdir(exist_ok=True, parents=True)
        for dep, facets in x['direct'].items():
            for ext, digest in facets.items():
                actual = sha(Path(str(lib / Path(*dep.split('.')))+ext))
                if a.record: x['direct'][dep][ext] = actual
                else: assert actual == digest, (k, dep, ext)
        for name, digest in x['sdk'].items():
            assert sha(a.sdk / name) == digest, (k, name)
        if x['category'] == 'research':
            f = src / file
            f.parent.mkdir(exist_ok=True, parents=True)
            f.write_text(texts[k])
            assert sha(f) == x['sourceSha'], k
            inherited = (a.baseline_imports / rel) if a.baseline_imports else None
            parent = parent_graph.get(k, {})
            if inherited and parent.get('sourceSha') == x['sourceSha'] and parent.get('direct') == x['direct'] and all(Path(str(inherited)+ext).is_file() and
                                 sha(Path(str(inherited)+ext)) == digest for ext, digest in (parent['facets'] if a.record else x['facets']).items()):
                for ext in x['facets']:
                    Path(str(output)+ext).symlink_to(Path(str(inherited)+ext))
            else:
                subprocess.run([a.sdk/'bin/lean', '-j1', '-DwarningAsError=true', '-DmaxHeartbeats=1600000',
                                '--root='+str(src), '-o', output.with_suffix('.olean'), f],
                               env=env, check=True)
        else:
            base = a.product if x['category'] == 'product' else (a.cli or a.product/'.lake/packages/Cli')
            assert sha(base / file) == x['sourceSha'], k
            for ext in x['facets']:
                Path(str(output)+ext).symlink_to(Path(str(a.product_imports / rel)+ext))
        for ext, digest in x['facets'].items():
            actual = sha(Path(str(output)+ext))
            if a.record: x['facets'][ext] = actual
            else: assert actual == digest, (k, ext)
        done.add(k)
if a.record:
    (a.stage/'sources.json.gz').write_bytes(gzip.compress(json.dumps(graph,sort_keys=True).encode(),mtime=0))
for term in ['ModePublication', 'RawMode']:
    subprocess.run([a.sdk/'bin/leanchecker', term], env=env, check=True)
print('Verified sources, direct bindings and facets for', len(graph), 'modules')
