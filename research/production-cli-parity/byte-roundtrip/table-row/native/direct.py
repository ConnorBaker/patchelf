"""Independently reconcile direct project imports with every compiler setup."""
import concurrent.futures, gzip, hashlib, json, os, subprocess, sys
from pathlib import Path
stage, sdk = map(Path, sys.argv[1:])
src = stage / 'product/lean'
cli = src / '.lake/packages/Cli'
roots = [p / '.lake/build/lib/lean' for p in [src,cli]]
bind = json.loads(gzip.decompress((stage/'bindings.json.gz').read_bytes()))
setups = bind['setups']
env = dict(os.environ, LEAN_PATH=':'.join(map(str,roots)))

def inspect(name):
    p = (cli if name.startswith('Cli.') else src) / (name.replace('.','/')+'.lean')
    outputs = subprocess.check_output([sdk/'bin/lean','--deps',p],cwd=src,env=env,text=True).splitlines()
    direct = [str(Path(line).relative_to(root).with_suffix('')).replace('/','.') for line in outputs for root in roots if Path(line).is_relative_to(root)]
    assert set(direct) <= setups.keys()
    row = dict(sourceSHA256=hashlib.sha256(p.read_bytes()).hexdigest(),directProject=direct,
               directProjectCount=len(direct),directSDKCount=len(outputs)-len(direct))
    return name,row

with concurrent.futures.ThreadPoolExecutor(6) as ex:
    rows = dict(ex.map(inspect,setups))
for n,row in rows.items():
    reach = set(row['directProject'])
    while True:
        next_reach = reach.union(*(rows[i]['directProject'] for i in reach))
        if next_reach == reach: break
        reach = next_reach
    assert reach == setups[n]['imports'].keys(),(n,reach ^ setups[n]['imports'].keys())
    row['transitiveCount'] = len(reach)
print(len(rows),sum(r['directProjectCount'] for r in rows.values()),sum(r['transitiveCount'] for r in rows.values()),rows['Patchelf.Main']['transitiveCount'])
(stage/'per-module.json.gz').write_bytes(gzip.compress((json.dumps(rows,sort_keys=True,indent=2)+'\n').encode(),mtime=0))
