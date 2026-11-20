"""python3 replay.py GIT_REPO PRODUCT_FACETS CLI_LIB LEAN_SDK EMPTY_WORK"""
import concurrent.futures, gzip, hashlib, json, os, pathlib, subprocess, sys
from pathlib import Path
here = Path(__file__).resolve().parent
repo, product, cli, sdk, work = map(lambda x: Path(x).resolve(), sys.argv[1:])
work.mkdir()
source = work / 'source'
lib = work / 'lib'
out = work / 'out'
for folder in [source, lib, out]:
    folder.mkdir()
env = {**os.environ, 'LEAN_PATH': os.pathsep.join(map(str, [lib, product, cli])),
       'PATH': str(sdk/'bin') + os.pathsep + os.environ['PATH'], 'GAP_OUTPUT': str(out)}
def sha(bs):
    return hashlib.sha256(bs).hexdigest()
graph = json.loads(gzip.decompress((here/'sources.json.gz').read_bytes()))
research = {n for n in graph if not n.startswith(('Cli.', 'Patchelf'))}
for n, data in graph.items():
    rel = Path(*n.split('.'))
    if n in research:
        local = here/'source'/rel.with_suffix('.lean')
        bs = local.read_bytes()
        assert sha(bs) == data['sourceSha'], n
        (source/local.name).write_bytes(bs)
    else:
        root = cli if n.startswith('Cli.') else product
        for name, digest in data['facets'].items():
            assert sha((root/rel.parent/name).read_bytes()) == digest, (n, name)
    for path, digest in data['sdk'].items():
        assert sha((sdk/path).read_bytes()) == digest, path
(source/'GapRun.lean').write_bytes((here/'source/GapRun.lean').read_bytes())
def call(cmd):
    return subprocess.check_output(cmd, cwd=source, env=env, text=True, stderr=subprocess.STDOUT)
def build(n):
    log = call([sdk/'bin/lean','-DwarningAsError=true','-o',lib/(n+'.olean'),n+'.lean'])
    assert 'sorryAx' not in log, log
    assert sha((lib/(n+'.olean')).read_bytes()) == graph[n]['objectSha'], n
done = set()
while done != research:
    ready = {n for n in research-done if graph[n]['direct'].keys() & research <= done}
    assert ready
    with concurrent.futures.ThreadPoolExecutor(3) as ex:
        list(ex.map(build, sorted(ready)))
    done |= ready
print(call([sdk/'bin/leanchecker','OriginalGap']))
rows = json.loads((here/'controls.json').read_text())
raw = gzip.decompress((here/'fixtures.bin.gz').read_bytes())
pos = 0
files = []
for i,r in enumerate(rows):
    data = raw[pos:pos+r['bytes']]
    pos += len(data)
    assert sha(data) == r['source']
    p = work/f'input-{i}.elf'
    p.write_bytes(data)
    files.append(p)
assert pos == len(raw)
print(call([sdk/'bin/lean','--run','GapRun.lean',*files]))
for i,r in enumerate(rows):
    p = out/f'{i}.elf'
    assert (sha(p.read_bytes()) if p.exists() else None) == r['output']
print('PASS',len(research),'research modules,',len(graph),'project bindings,',len(rows),'controls')
