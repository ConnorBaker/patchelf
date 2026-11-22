"""Price the typed ByteRoundtrip implementation against the final actual caller on the shared eight fixtures."""
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import tempfile

def compare(here, repo, history, sdk, lo, up, fixtures):
    records=json.loads(gzip.decompress(history.read_bytes()))
    with tempfile.TemporaryDirectory(prefix='layout-geometry-comparison-') as tmp:
        root=Path(tmp).resolve()
        env=os.environ|dict(LEAN_PATH=os.pathsep.join(map(str,(root,up,lo))),PATH=f"{sdk}:{os.environ['PATH']}")
        def run(*cmd):
            result = sp.run(cmd, cwd=root, env=env, text=True, capture_output=True)
            if result.returncode:
                raise RuntimeError(f"{cmd}: {result.stderr}{result.stdout}")
            return result.stdout
        extra = ['Patchelf.Elf.Tactic.SpliceSimprocAttr', 'Patchelf.Elf.Tactic.SpliceSimproc',
                 'Patchelf.Elf.ByteRoundtrip']
        # Lean elects a whole root package. Expose the unchanged native facets
        # under that same Patchelf directory without shadowing the three rebuilds.
        for file in (lo / 'Patchelf').rglob('*'):
            if not file.is_file() or file.suffix == '.lean':
                continue
            rel = file.relative_to(lo)
            if '.'.join((*rel.parts[:-1], rel.name.split('.')[0])) in extra:
                continue
            dest = root / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.symlink_to(file)
        for name in extra:
            rel=Path(*name.split('.')).with_suffix('.lean');dst=root/rel;dst.parent.mkdir(parents=True,exist_ok=True)
            dst.write_bytes(run('git','-C',repo,'show','3785b44c:lean/'+str(rel)).encode())
            run(sdk/'lean','-DwarningAsError=true','-o',rel.with_suffix('.olean'),rel)
        (root/'MovedHeaders.lean').write_text(run('git','-C',repo,'cat-file','blob',records['MovedHeaders']['blob']))
        for src,dst in [('roundtrip-comparison','LayoutPayload'),('LayoutCommit','LayoutCommit'),('Survey','Survey')]:
            shutil.copyfile(here/(src+'.lean'),root/(dst+'.lean'))
        for n in ('MovedHeaders','LayoutPayload','LayoutCommit'):
            run(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
        assert not run(sdk/'leanchecker','LayoutCommit')
        graph=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
        seen={}
        def visit(name):
            if name in seen:return
            if name in graph and not (root/(name.replace('.','/')+'.lean')).exists():
                ds=graph[name]['direct'];sz=graph[name]['lines']
            else:
                rel=Path(*name.split('.')).with_suffix('.lean')
                selected=run(sdk/'lean','--deps',rel).splitlines()
                ds=set()
                for t in map(Path,selected):
                    if t.is_relative_to(sdk.parent/'lib/lean'): continue
                    owned=next(p for p in (root,up,lo) if t.is_relative_to(p))
                    ds.add('.'.join(t.relative_to(owned).with_suffix('').parts))
                sz=len((root/rel).read_bytes().splitlines())
            seen[name]=(sz,sorted(ds))
            for d in ds:visit(d)
        visit('LayoutCommit')
        for k,case in fixtures.items():
            assert run(sdk/'lean','--run','Survey.lean',up/('src'+k),root/'out').strip().splitlines()==case['logs']
        return dict(modules=len(seen),lines=sum(x[0] for x in seen.values()),edges=sum(len(x[1]) for x in seen.values()))
