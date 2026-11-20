#!/usr/bin/env python3
"""Build the exact elected caller closure, optionally reusing a matching verified parent."""
import argparse,gzip,hashlib,json,os,shutil,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
for n in ('repo','lake','mathlib','out'):p.add_argument('--'+n,required=True,type=Path)
p.add_argument('--parent-imports',type=Path);p.add_argument('--prepare-only',action='store_true')
a=p.parse_args();out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
package='research/dynamic-path-window/insertion/placement/comparison'
base=a.repo.resolve()/package
subprocess.run(['python3',base/'runtime-relocation-fields/reconstruct.py','--repo',a.repo.resolve(),
    '--catalogue',base/'runtime-relocation-query-policy/sources.json','--out',out/'parent-source'],check=True)
sha=lambda file:hashlib.sha256(file.read_bytes()).hexdigest()
graph=json.loads(gzip.decompress((here/'compiler-dependencies.json.gz').read_bytes()))
old=json.loads(gzip.decompress((here.parent/'relocation-policy-independent/compiler-dependencies.json.gz').read_bytes()))
changes=json.loads((here/'sources.json').read_text())['modules']
sources=out/'sources';imports=out/'imports';sources.mkdir();imports.mkdir()
for n,entry in graph.items():
    f=(here if changes.get(n,{}).get('from_package') else out/'parent-source')/(n+'.lean')
    assert sha(f)==entry['source_sha256'],n
    shutil.copyfile(f,sources/f.name)
env={k:v for k,v in os.environ.items() if k in ('HOME','LANG','LC_ALL','TMPDIR','PATH')};env['LEAN_PATH']=str(imports)
sdk=a.lake.resolve();built={};reused=set();planned=set()
def build(n):
    if n in built:return
    for k in graph[n]['deps']:build(k)
    previous=old.get(n,{})
    candidate=(a.parent_imports/(n+'.olean')) if a.parent_imports else None
    same=previous.get('source_sha256')==graph[n]['source_sha256'] and set(previous['deps'])==set(graph[n]['deps'])
    if candidate and same and all(k in reused for k in graph[n]['deps']) and candidate.is_file() and sha(candidate)==previous['artifact_sha256']:
        (imports/(n+'.olean')).symlink_to(candidate.resolve());reused.add(n)
    else:
        planned.add(n)
        if not a.prepare_only:
            args=[sdk,'env','lean','-DmaxHeartbeats=200000','-R',str(sources),'-o',str(imports/(n+'.olean')),str(sources/(n+'.lean'))]
            r=subprocess.run(args,cwd=a.mathlib,env=env,text=True,capture_output=True)
            if r.returncode or 'warning:' in r.stdout+r.stderr:raise RuntimeError((n,r.stdout+r.stderr))
    built[n]=graph[n]['source_sha256']
for root in graph:build(root)
(out/'build.json').write_text(json.dumps(dict(sources=built,fresh=sorted(planned),reused=sorted(reused),prepare_only=a.prepare_only),indent=2)+'\n')
print(f'{len(built)} sources, {len(planned)} fresh, {len(reused)} source-transitively matching parent artifacts')
