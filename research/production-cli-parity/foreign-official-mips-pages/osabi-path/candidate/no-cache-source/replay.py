"""Rebuild the actual grouped cache research client over a verified 391 product prefix."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile

p=argparse.ArgumentParser()
for arg in ['repo','sdk','product']:
    p.add_argument('--'+arg,required=True,type=Path)
p.add_argument('--header-src',type=Path,help='exact HeaderWords and HeaderView sources if absent from Git')
a=p.parse_args()
q=Path(__file__).resolve().parent
graph=json.loads(gzip.decompress((q/'bindings.json.gz').read_bytes()))
official=json.loads(gzip.decompress((q.parent/'bindings.json.gz').read_bytes()))
digest=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp)
    src=w/'src';lib=w/'lib';src.mkdir();lib.mkdir()
    env={**os.environ,'LEAN_PATH':str(lib),'PATH':str(a.sdk)+':'+os.environ['PATH']}
    done=set()
    def build(n):
        if n in done:return
        node=graph[n];rel=Path(*n.split('.'))
        for dep,h in node['direct'].items():
            build(dep)
            assert graph[dep]['facets']['.olean']==h
        f=src/rel.with_suffix('.lean');o=lib/rel.with_suffix('.olean')
        o.parent.mkdir(exist_ok=True,parents=True)
        if n in official:
            f=a.product/rel.with_suffix('.lean')
            t=official[n]
            assert t['direct']==node['direct'] and t['source']==node['source'] and t['artifact']==node['facets']['.olean']
            for ext,h in node['facets'].items():
                target=a.product/rel.with_suffix(ext)
                assert digest(target)==h
                o.with_suffix(ext).symlink_to(target)
        else:
            if (q/f.name).exists():f.write_bytes((q/f.name).read_bytes())
            else:
                r=subprocess.run(['git','-C',a.repo,'cat-file','blob',node['blob']],capture_output=True)
                if r.returncode:
                    assert a.header_src and n in ['HeaderWords','HeaderView'],n
                    f.write_bytes((a.header_src/f.name).read_bytes())
                else:f.write_bytes(r.stdout)
            subprocess.run([a.sdk/'lean','-DwarningAsError=true','-o',o,f.relative_to(src)],cwd=src,env=env,check=True)
        assert digest(f)==node['source'],n
        for ext,h in node['facets'].items():assert digest(o.with_suffix(ext))==h,(n,ext)
        ds={}
        for line in subprocess.check_output([a.sdk/'lean','--deps',f],env=env,text=True).splitlines():
            z=Path(line)
            if z.is_relative_to(lib):ds['.'.join(z.relative_to(lib).with_suffix('').parts)]=digest(z)
        assert ds==node['direct'],n
        done.add(n)
    build('GroupCache')
    subprocess.run([a.sdk/'leanchecker','GroupCache'],env=env,check=True)
    project=q.parents[2]
    create=runpy.run_path(str(project/'same-spelling-mode/replay.py'))['prepare']
    base=bytearray(gzip.decompress((project/'version-filename-origin/source.gz').read_bytes()))
    base[772:780]=bytes.fromhex('01000000cd000000')
    split=create(base,'split-order')
    obj=runpy.run_path(str(q.parents[1]/'retained/fixtures.py'))['make']
    files={'split':split,'at7':obj(split,7),'at8':obj(split,8),'mapped-cache':create(base,'cache'),
           'named-cache':gzip.decompress((project/'mode-only/native-799efe3a/named-cache.elf.gz').read_bytes())}
    for n,b in files.items():(w/n).write_bytes(b)
    env['ELF_CASES']=':'.join(str(w/n) for n in files)
    actual=subprocess.check_output([a.sdk/'lean','-DwarningAsError=true',q/'CacheCases.lean'],env=env)
    assert actual==(q/'cases.txt').read_bytes(),actual
    print(len(done),'source and facet records; ten source controls and kernel passed')
