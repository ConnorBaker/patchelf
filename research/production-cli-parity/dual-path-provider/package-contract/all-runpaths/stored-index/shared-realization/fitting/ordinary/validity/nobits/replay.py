"""Rebuild the affected source closure against the frozen ordinary command graph."""
import argparse
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from graphlib import TopologicalSorter
from pathlib import Path

here = Path(__file__).resolve().parent
command = here.parents[1] / 'command'

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def frozen(file):
    return json.loads(gzip.decompress((command / file).read_bytes()))

def build(sdk, upper, lower, work):
    records = frozen('sources.json.gz')
    prior = frozen('final-replay.json.gz')
    env = os.environ | {'LEAN_PATH': os.pathsep.join(map(str, [work, upper, lower])),
                        'PATH': str(sdk) + os.pathsep + os.environ['PATH']}
    def call(*args):
        return subprocess.check_output(args, env=env, cwd=work, text=True).strip()
    assert call(sdk / 'lean', '--version') == prior['version']
    changed = {'CanonicalSections', 'CanonicalModel', 'CanonicalSource'}
    fresh = set(changed)
    bindings = {}
    sources = {}
    for n in TopologicalSorter({n:r['direct'] for n,r in records.items()}).static_order():
        row = records[n]
        leaf = Path(*n.split('.')).with_suffix('.lean')
        src = (lower if row['from'] in {'product','cli'} else upper) / leaf
        assert digest(src) == row['sha256'], n
        pin = prior['bindings'][n]
        assert all(digest(src.with_suffix(e)) == v for e,v in pin['facets'].items()), n
        assert pin['direct'] == {m:prior['bindings'][m]['facets']['.olean'] for m in row['direct']}, n
        if fresh.intersection(row['direct']):
            fresh.add(n)
        if n in fresh:
            shutil.copyfile(src, work / leaf)
        else:
            bindings[n] = pin
        sources[n] = row['sha256']
    call('patch', '--batch', '-p1', '-i', here / 'reader-support.patch')
    order = TopologicalSorter({n:records[n]['direct'] for n in records}).static_order()
    for n in order:
        if n not in fresh:
            continue
        f = work / (n + '.lean')
        sources[n] = digest(f)
        assert (sources[n] != records[n]['sha256']) == (n in changed)
        dep = {}
        for d in map(Path,call(sdk/'lean','--deps', f).splitlines()):
            root = next((r for r in [work,upper,lower] if d.is_relative_to(r)), None)
            if root:
                m = '.'.join(d.relative_to(root).with_suffix('').parts)
                dep[m] = digest(d)
                assert (root == work) == (m in fresh), (n,m)
            else:
                assert d.resolve().is_relative_to(sdk.parent/'lib/lean'), d
        assert dep == {m:bindings[m]['facets']['.olean'] for m in records[n]['direct']}, n
        result = call(sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f)
        assert 'warning:' not in result
        bindings[n] = {'facets':{'.olean':digest(f.with_suffix('.olean'))},'direct':dep}
        print('rebuilt', n, flush=True)
    for leaf in ['OriginalFamily','VerifyCommand']:
        call(sdk/'leanchecker',leaf)
    audited = call(sdk/'lean','-DwarningAsError=true',upper/'Audit.lean')
    costs = {}
    for label, roots in [('source theorem',['OriginalFamily']),('certifier',['CertifiedFile']),
                         ('file runner',['VerifyCommand']),('union',['OriginalFamily','VerifyCommand'])]:
        graph = set()
        def visit(n):
            if n not in graph:
                graph.add(n)
                for m in records[n]['direct']:
                    visit(m)
        for n in roots:
            visit(n)
        def count(n, field):
            if n not in changed:
                return records[n][field]
            lines=(work/(n+'.lean')).read_text().splitlines()
            return len(lines) if field=='physical' else sum(bool(l.strip()) for l in lines)
        costs[label] = {'modules':len(graph),'edges':sum(len(records[n]['direct']) for n in graph),
                        **{k:sum(count(n,k) for n in graph) for k in ['physical','nonblank']}}
    return env, {'bindings':bindings,'sources':sources,'cost':costs,'rebuilt':sorted(fresh),
                 'changed':sorted(changed),'audit':audited,'kernel':['OriginalFamily','VerifyCommand'],
                 'product':prior['product'],'version':prior['version']}

def main():
    sys.dont_write_bytecode = True
    import controls
    p = argparse.ArgumentParser(description=__doc__)
    for name in ['sdk','upper','lower','evidence']:
        p.add_argument('--'+name, required=True, type=Path)
    a = p.parse_args()
    with tempfile.TemporaryDirectory(prefix='nobits-ordinary-') as tmp:
        w = Path(tmp)
        env, result = build(a.sdk.resolve(),a.upper.resolve(),a.lower.resolve(),w)
        rows = controls.run(a.sdk.resolve(),w,env,here.parents[1])
        aliases = controls.aliases(a.sdk.resolve(),w,env,here.parents[1])
        a.evidence.mkdir(exist_ok=True)
        (a.evidence/'aliases.json').write_text(json.dumps(aliases,indent=2)+'\n')
        (a.evidence/'rebuild.json.gz').write_bytes(gzip.compress(json.dumps(result,sort_keys=True).encode(),mtime=0))
        (a.evidence/'cases.json').write_text(json.dumps(rows,indent=2)+'\n')

if __name__ == '__main__':
    main()
