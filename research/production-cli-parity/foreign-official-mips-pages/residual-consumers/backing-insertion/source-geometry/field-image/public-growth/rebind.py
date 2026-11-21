"""Rebuild the additive proof on both compiler tiers, verifying all selected module bindings."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--base', type=Path, required=True, help='bound original 678 project library')
p.add_argument('inputs', type=Path, nargs=2, metavar='ELF')
args=p.parse_args()
base=args.base.resolve()
here=Path(__file__).resolve().parent
field=here.parent
load=lambda f:json.loads(f.read_text())
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
ours=load(here/'bindings.json')
fixture_paths=[v.resolve() for v in args.inputs]
assert [sha(x) for x in fixture_paths]==[ours['sourceInputs'][n] for n in ('free','occupied')]
graph={}
for f in (field/'bindings.json',field/'observers/bindings.json',field/'source-layout/bindings.json'):
    graph.update(load(f))
graph.update(ours['modules'])
for historical in (True,False):
    roots=[base] if historical else [Path(v).resolve() for v in os.environ['LEAN_PATH'].split(os.pathsep)]
    with TemporaryDirectory() as tmp:
        d=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[d,*roots])))
        def run(*cmd,**kwargs):return subprocess.run(cmd,cwd=d,env=env,check=True,**kwargs)
        new=('Early','Dispatch') if historical else ('Early','Dispatch','Original','Cases')
        for n in new:
            src=d/(n+'.lean');shutil.copyfile(here/src.name,src)
            if historical and n=='Dispatch':
                run('patch','-s','-p0','-i',here/'historical.patch')
            pin=(ours['historical'] if historical else ours['modules'])[n]
            assert sha(src)==pin['source'],n
            run('lean','-DwarningAsError=true','-o',n+'.olean',src.name)
            assert sha(src.with_suffix('.olean'))==pin['artifact'],n
        seen=set()
        def verify(n):
            if n in seen:return
            seen.add(n)
            rel=Path(*n.split('.')).with_suffix('.olean')
            af=next(x/rel for x in [d,*roots] if (x/rel).is_file())
            if historical:
                pin=ours['historical'][n]['artifact'] if n in new else graph[n]['baseArtifact']
            else:
                pin=graph[n]['artifact']
            assert sha(af)==pin,n
            for dep in graph[n]['imports']:verify(dep)
        verify(new[-1])
        run('leanchecker',new[-1])
        if not historical:
            run('leanchecker','Original')
            result=run('lean','-DwarningAsError=true','--run','Cases.lean',*fixture_paths,capture_output=True)
            assert result.stdout==(here/'cases.log').read_bytes()
        print('Verified',new[-1],len(seen),'modules',flush=True)
