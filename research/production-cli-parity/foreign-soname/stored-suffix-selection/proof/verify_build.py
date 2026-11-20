"""Audit the frozen incremental candidate using the independently sealed cce facet census."""
import argparse, gzip, hashlib, json, subprocess
from pathlib import Path

cli = argparse.ArgumentParser(description=__doc__)
for k in ('production', 'parent-records', 'log', 'inventory', 'report'):
    cli.add_argument('--'+k, type=Path, required=True)
a = cli.parse_args()
prod = a.production.resolve()
build = prod/'lean/.lake/build'
lib = build/'lib/lean'
clilib = prod/'lean/.lake/packages/Cli/.lake/build/lib/lean'
read = lambda p: json.loads(gzip.decompress(p.read_bytes()))
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
git = lambda *args: subprocess.check_output(['git','-C',prod,*args]).decode().strip()
assert git('rev-parse','HEAD') == 'f39b5b1b60495779bab654e309ec1092a117eea7'
assert git('diff','--name-only','cce725c4','HEAD') == 'lean/Patchelf/Elf/ClassSoname.lean'
parent = a.parent_records
records = read(parent/'compiler-records.json.gz')
facets = read(parent/'facets.json.gz')
binding = read(parent/'bindings.json.gz')
cli_hash = {(m,k):h for _,m,k,h in binding if m.startswith('Cli')}
checks = {}
fresh = []
facet_record = {}
for m,ext,h in facets:
    stem = Path(m.replace('.','/'))
    base = build/'ir' if ext.startswith('.c') else lib
    p = base/(str(stem)+ext)
    facet_record[m,ext] = digest(p)
for r in records:
    m = r['module']
    stem = m.replace('.','/')
    setup = build/'ir'/(stem+'.setup.json')
    trace = lib/(stem+'.trace')
    imports = json.loads(setup.read_bytes())['importArts']
    path = prod/'lean'/(stem+'.lean')
    gitpath = path.relative_to(prod).as_posix()
    assert git('hash-object',str(path)) == git('rev-parse','HEAD:'+gitpath)
    changed = m == 'Patchelf.Elf.ClassSoname'
    assert (digest(path) != r['source_sha256']) == changed
    rev = changed or 'Patchelf.Elf.ClassSoname' in imports
    if rev:
        fresh.append(m)
        assert f'Built {m} (' in a.log.read_text()
        assert str(path) in json.loads(trace.read_bytes())['log'][0]['message']
    else:
        assert digest(trace) == r['trace_sha256'] and digest(setup) == r['setup_sha256'],m
        assert all(facet_record[n,e] == h for n,e,h in facets if n == m),m
    counts = 0
    for name,arts in imports.items():
        for actual in map(Path, arts):
            prefix = name.split('.')[-1]
            ext = actual.name.removeprefix(prefix)
            k = (name,ext)
            if k in facet_record:
                expected = facet_record[k]
            else:
                expected = cli_hash[(name,actual.name)]
            assert digest(actual) == expected,(m,name,actual)
            if rev:
                selected = (lib if k in facet_record else clilib)/(name.replace('.','/')+ext)
                assert actual.resolve() == selected.resolve(),actual
            counts += 1
    checks[m] = dict(fresh=rev,source=digest(path),setup=digest(setup),trace=digest(trace),imports=counts)
assert set(fresh)=={'Patchelf.Elf.ClassSoname','Patchelf.Main','Patchelf.CLI.Flags'}
inventory = read(a.inventory)['nodes']
for m,r in inventory.items():
    if r['owner']=='research':
        continue
    name=m.replace('/','.')
    expected = facet_record.get((name,'.olean')) or cli_hash[(name,m.split('/')[-1]+'.olean')]
    assert r['artifact']==expected,(name,'public closure')
exe = digest(build/'bin/patchelf')
assert exe == 'e6a95c5e53d7ac2d6e7cd61bbf87c28d073f2b6939b3d6180b8ec97abaede9e0'
report = dict(candidate=git('rev-parse','HEAD'),binary=exe,reverse=fresh,bindings=sum(x['imports'] for x in checks.values()),
              modules=checks,facets=[[m,e,h] for (m,e),h in facet_record.items()],
              publicMatched=sum(r['owner']!='research' for r in inventory.values()))
a.report.write_bytes(gzip.compress(json.dumps(report,sort_keys=True).encode(),mtime=0))
print(len(checks),len(facet_record),fresh,report['bindings'],report['publicMatched'])
