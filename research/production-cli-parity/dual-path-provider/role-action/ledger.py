"""Hash the reachable project source, compiled facets and actual direct edges."""
from pathlib import Path
import hashlib, os, json, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here, tier, sdk = Path.cwd(), Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
env = dict(os.environ, LEAN_PATH=f'{here}:{tier}')
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def record(name):
    rel = Path(*name.split('.'))
    root = here if (here/rel.with_suffix('.lean')).exists() else tier
    src = root/rel.with_suffix('.lean')
    deps = subprocess.check_output([sdk/'lean','--deps',src],env=env,text=True)
    direct = {}
    for path in map(Path,deps.splitlines()):
        for base in [here,tier]:
            if path.is_relative_to(base):
                key = '.'.join(path.relative_to(base).with_suffix('').parts)
                direct[key] = sha(path)
                break
    return name,dict(source=sha(src),physical=len(src.read_bytes().splitlines()),direct=direct,
                      facets={p.name[len(rel.name):]:sha(p) for p in src.parent.glob(rel.name+'.*')
                              if p.name.endswith(('.olean','.private','.server','.ir'))})
nodes = {}
queue = {'Goal64','Collision','SourceCases'}
with ThreadPoolExecutor(4) as pool:
    while queue:
        records = dict(pool.map(record,sorted(queue)))
        nodes.update(records)
        queue = {k for v in records.values() for k in v['direct']} - nodes.keys()
for name,v in nodes.items():
    for k,h in v['direct'].items():
        assert nodes[k]['facets']['.olean']==h,(name,k)
print(json.dumps(nodes,sort_keys=True,separators=(',',':')))
