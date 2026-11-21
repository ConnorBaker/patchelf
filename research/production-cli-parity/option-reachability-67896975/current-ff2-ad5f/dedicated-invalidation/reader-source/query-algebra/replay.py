"""Verify the original b61 subset and two isolated proof routes on Lean 4.29.1."""
import argparse
import graphlib
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
for key in ['repo','donor','sdk-bin','cache']:
    p.add_argument('--'+key, required=True, type=Path)
a=p.parse_args()
repo,donor,sdk,cache=map(Path.resolve,[a.repo,a.donor,a.sdk_bin,a.cache])
here=Path(__file__).resolve().parent
version='b61dc956d23b8caf5b8bed53e8d147a956021fec'
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def manifest(f): return json.loads(gzip.decompress(f.read_bytes()))
def check(f,h): assert sha(f)==h, str(f)
check(cache,'e1cba0cb730904a9c39a7bdb79a4fff0b8d008de31a9b19efa5045a7465e5382')
for mode,changed in [('frozen',{'QAudit','WPTrial','TraceWP','Shadow','Cases','QueryTrace'}),
                     ('ablation',{'Patchelf.Elf.StoredNeeded','Patchelf.Elf.ClassCacheInvalidation','CacheReaderLaw','QueryTrace'})]:
    rows=manifest(here/(mode+'.json.gz'))
    with tempfile.TemporaryDirectory(prefix='stored-query-proof-') as d:
        w=Path(d)
        env=dict(os.environ,PATH=f"{sdk}:{os.environ['PATH']}",LEAN_PATH=str(w))
        def run(*argv):
            return subprocess.check_output(argv,cwd=w,env=env,text=True,stderr=subprocess.STDOUT)
        for n in graphlib.TopologicalSorter({n:v['direct'] for n,v in rows.items()}).static_order():
            row=rows[n];stem=Path(*n.split('.'));source=stem.with_suffix('.lean');file=w/source
            file.parent.mkdir(exist_ok=True,parents=True)
            if n.startswith('Patchelf.'):
                file.write_bytes(subprocess.check_output(['git','-C',repo,'show',version+':lean/'+str(source)]))
                if n=='Patchelf.Elf.StoredNeeded' and mode=='ablation':
                    subprocess.run(['patch','--silent',file,here/'StoredNeeded.patch'],check=True)
            else:
                shutil.copyfile((here.parent if n=='CacheReaderLaw' else here)/source,file)
            check(file,row['source'])
            deps={}
            for item in run('lean','--deps',source).splitlines():
                edge=Path(item)
                if edge.is_relative_to(w): deps['.'.join(edge.relative_to(w).with_suffix('').parts)]=sha(edge)
            assert deps==row['direct'],n
            if n in changed:
                res=run('lean','-DwarningAsError=true','-o',stem.with_suffix('.olean'),source)
                assert 'sorryAx' not in res
            for ext,h in {'.olean':row['artifact'],**row['facets']}.items():
                sub=stem.with_suffix(ext)
                if n not in changed: (w/sub).symlink_to(donor/sub)
                check(w/sub,h)
        run('leanchecker',*sorted(changed))
        if mode=='frozen':
            print(run('lean','--run','Cases.lean',cache).strip())
        print(f'{mode}: {len(rows)} checked source/facet groups, {sum(len(v["direct"]) for v in rows.values())} checked direct project imports, {len(changed)} freshly compiled and kernel-checked')
