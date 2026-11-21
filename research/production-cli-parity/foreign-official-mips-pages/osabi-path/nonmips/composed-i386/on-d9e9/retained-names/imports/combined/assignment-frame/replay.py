"""Rebuild the source guard on a verified FE6e VM tier and run the four source-only cases."""
import argparse, graphlib, gzip, hashlib, json, os, subprocess, tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
for name in ['repo','sdk','lib']:
    p.add_argument('--'+name,type=Path,required=True)
a=p.parse_args();repo,sdk,lib=map(Path.resolve,(a.repo,a.sdk,a.lib))
rows=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
routes=json.loads(gzip.decompress((here/'routes.json.gz').read_bytes()))
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def git(ref): return subprocess.check_output(['git','-C',repo,'show',ref])
with tempfile.TemporaryDirectory(prefix='i386-import-guard-') as temp:
    work=Path(temp)
    env=dict(os.environ,PATH=str(sdk/'bin')+':'+os.environ['PATH'],LEAN_PATH=str(work))
    def call(*cmd):return subprocess.check_output(cmd,env=env,cwd=work,text=True)
    for name in graphlib.TopologicalSorter({k: list(r['direct']) for k,r in rows.items()}).static_order():
        row,route=rows[name],routes[name]
        source=work/(name+'.lean');olean=source.with_suffix('.olean')
        if 'product' in route:
            source.parent.mkdir(parents=True,exist_ok=True)
            for e in ['.lean','.olean','.ir','.olean.private','.olean.server']:
                src=lib/(name+e)
                dst=work/(name+e)
                dst.symlink_to(src)
        else:
            source.write_bytes((here/'source'/route['local']).read_bytes() if 'local' in route else git(route['git']))
            call(sdk/'bin/lean','-DwarningAsError=true','-o',str(olean.relative_to(work)),str(source.relative_to(work)))
        assert sha(source)==row['source'] and sha(olean)==row['artifact'],name
        deps=call(sdk/'bin/lean','--deps',source).splitlines()
        found={}
        for d in deps:
            f=Path(d)
            if f.is_relative_to(work):
                dep=f.relative_to(work).with_suffix('').as_posix()
                found[dep]=sha(f)
        assert found==row['direct'],name
    call(sdk/'bin/leanchecker','ImportGuard','ImportCases','DirectImports','DirectCases')
    (work/'input').write_bytes(git('2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'))
    out=call(sdk/'bin/lean','--run','ImportCases.lean','input')
    assert out==(here/'admitted.log').read_text()
    direct=call(sdk/'bin/lean','--run','DirectCases.lean','input')
    assert direct==(here/'direct.log').read_text()
    print('Verified',len(rows),'source/artifact pairs, four kernels and four original cases at both endpoints.')
