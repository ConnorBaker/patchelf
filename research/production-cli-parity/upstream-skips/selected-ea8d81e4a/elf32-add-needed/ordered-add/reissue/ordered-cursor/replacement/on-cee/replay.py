"""Strictly rebuild the 44 provider proof modules on the authenticated cee lower."""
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
rows = json.load(gzip.open(here/'public.gz'))
parent = json.load(gzip.open(here/'../../grouped-slots/combined/combo-public.gz'))

def rel(m): return Path(*m.split('.'))
def check(base, m):
    for suffix, digest in {'.lean': rows[m]['source'], **rows[m]['facets']}.items():
        f = base/rel(m).with_suffix(suffix)
        assert hashlib.file_digest(f.open('rb'), 'sha256').hexdigest() == digest, f

with tempfile.TemporaryDirectory(prefix='provider-collision-') as tmp:
    work = Path(tmp)
    env = dict(os.environ, LEAN_PATH=str(work), PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    extras = set(rows) - set(parent)
    for m in set(rows) & set(parent):
        assert rows[m] == parent[m], m
        check(lower,m)
        target=work/rel(m)
        target.parent.mkdir(parents=True,exist_ok=True)
        for ext in ['.lean',*rows[m]['facets']]:
            src=lower/rel(m).with_suffix(ext)
            try: os.link(src.resolve(),target.with_suffix(ext))
            except OSError: shutil.copyfile(src,target.with_suffix(ext))
    for a in (here/'reused.tar.gz', here.parent/'fixtures.tar.gz'):
        with tarfile.open(a) as archive:
            for member in archive:
                target=work/member.name
                assert member.isfile() and target.resolve().is_relative_to(work)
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
    subprocess.run([sdk/'leanchecker','SlotPackage'],cwd=work,env=env,check=True)
    files=['add-needed-anchor.2','add-needed-anchor-stripped.2','ordinary.2']
    result=subprocess.check_output([sdk/'lean','--run',here/'PackageCases.lean',*files],cwd=work,env=env)
    assert result==(here/'package-cases.log').read_bytes()
    for f in files: assert (work/(f+'.certified')).read_bytes()==(work/(f+'-replace')).read_bytes()
    print('Verified 216 sources and interfaces, 44 fresh proof builds, the kernel, all 12 original classifications and 3 certified files.')
