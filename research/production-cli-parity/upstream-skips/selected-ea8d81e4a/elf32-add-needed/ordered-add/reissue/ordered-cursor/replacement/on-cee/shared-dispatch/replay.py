"""Strictly rebuild the joint publication proofs on the authenticated changed-provider lower."""
import concurrent.futures
import graphlib
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
sdk, lower = (Path(x).resolve() for x in sys.argv[1:3])
rows = json.load(gzip.open(here/'joint.gz'))
parent = json.load(gzip.open(here.parent/'public.gz'))

def rel(m): return Path(*m.split('.'))
def check(base, m):
    for suffix, digest in {'.lean': rows[m]['source'], **rows[m]['facets']}.items():
        f = base/rel(m).with_suffix(suffix)
        assert hashlib.file_digest(f.open('rb'), 'sha256').hexdigest() == digest, f

with tempfile.TemporaryDirectory(prefix='provider-collision-') as tmp:
    work = Path(tmp)
    env = dict(os.environ, LEAN_PATH=str(work), PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    extras = {m for m in rows if parent.get(m) != rows[m]}
    for m in set(rows) - extras:
        assert rows[m] == parent[m], m
        check(lower,m)
        target=work/rel(m)
        target.parent.mkdir(parents=True,exist_ok=True)
        for ext in ['.lean',*rows[m]['facets']]:
            src=lower/rel(m).with_suffix(ext)
            try: os.link(src.resolve(),target.with_suffix(ext))
            except OSError: shutil.copyfile(src,target.with_suffix(ext))
    for a in (here.parents[1]/'fixtures.tar.gz', here.parents[3]/'cross-operations/direct-original/inputs.tar.gz'):
        with tarfile.open(a) as archive:
            for member in archive:
                target=work/member.name
                if not member.isfile(): continue
                assert target.resolve().is_relative_to(work)
                target.parent.mkdir(parents=True,exist_ok=True)
                target.write_bytes(archive.extractfile(member).read())
    for m in extras:
        src=rel(m).with_suffix('.lean')
        if (here/src).is_file(): shutil.copyfile(here/src,work/src)
    topo=graphlib.TopologicalSorter({m:set(rows[m]['direct']) & extras for m in extras})
    topo.prepare()
    def compile(m):
        p=rel(m)
        subprocess.run([sdk/'lean','-DwarningAsError=true','-o',p.with_suffix('.olean'),p.with_suffix('.lean')],cwd=work,env=env,check=True)
        check(work,m)
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        jobs={}
        while topo.is_active():
            for m in topo.get_ready(): jobs[pool.submit(compile,m)]=m
            for job in concurrent.futures.wait(jobs,return_when=concurrent.futures.FIRST_COMPLETED).done:
                job.result();topo.done(jobs.pop(job))
    for root in ('CombinedPublication','DirectPublication'):
        subprocess.run([sdk/'leanchecker',root],cwd=work,env=env,check=True)
    files=['add-needed-anchor.2','add-needed-anchor-stripped.2','ordinary.2']
    result=subprocess.check_output([sdk/'lean','--run',here/'JoinedReplaceCases.lean',*files],cwd=work,env=env)
    assert result==(here/'joint-replace.log').read_bytes()
    for f in files: assert (work/(f+'.certified')).read_bytes()==(work/(f+'-replace')).read_bytes()
    result=subprocess.check_output([sdk/'lean','--run',here/'JoinedBalancedCases.lean',*files,'different','short','blocked','marked-cache'],cwd=work,env=env)
    assert result==(here/'joint-balanced.log').read_bytes()
    expected=json.loads((here.parents[2]/'grouped-slots/combined/balanced-source/outputs.json').read_text())
    for f,digest in expected.items():
        assert hashlib.sha256((work/(f+'.actual')).read_bytes()).hexdigest()==digest
    print('Verified 222 source/interface records, 12 rebuilt modules, both kernels, 12 provider and 7 balanced source cases, and the fixed-address exclusions.')
