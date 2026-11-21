"""Verify the complete sparse-block ordinary fitting certificate on its bound normal product."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ORDINARY = next(x for x in HERE.parents if x.name == 'ordinary')
def load(p):
    return json.loads(gzip.decompress(p.read_bytes()))
def digest(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def link(a,b):
    try:
        os.link(a.resolve(), b)
    except OSError:
        shutil.copyfile(a,b)

def sources(w):
    orig = load(ORDINARY/'command/sources.json.gz')
    base = load(HERE.parent/'bindings.json.gz')
    extra = load(HERE.parent/'sources.json.gz')
    for n in base:
        rel=Path(*n.split('.')).with_suffix('.lean')
        old=orig.get(n)
        if n in extra:
            txt=extra[n]
        elif old and old['from'] not in ('cli','product'):
            txt=(ORDINARY/'command'/rel).read_text() if old['from']=='here' else old['text']
        else:
            continue
        p=w/rel
        p.parent.mkdir(parents=True,exist_ok=True)
        # Start official patch targets at the parent command source.
        p.write_text((ORDINARY/'command'/rel).read_text() if old and old['from']=='here'
                     else old['text'] if old and 'text' in old else txt)
    for patch in ('validity/nobits/reader-support.patch','coverage/fallback-proof/construction-source.patch'):
        subprocess.run(['patch','--batch','-p1','-i',str(ORDINARY/patch)],cwd=w,check=True,stdout=subprocess.DEVNULL)
    for n,txt in extra.items():
        (w/Path(*n.split('.')).with_suffix('.lean')).write_text(txt)
    for p in w.rglob('*.lean'):
        n='.'.join(p.relative_to(w).with_suffix('').parts)
        assert digest(p)==base[n]['source'],n
    for n,txt in load(HERE/'changes.json.gz').items():
        (w/(n+'.lean')).write_text(txt)

def graph(w,product,sdk,warm):
    m=load(HERE/'bindings.json.gz')
    env=os.environ|{'LEAN_PATH':str(w),'PATH':str(sdk)+':'+os.environ['PATH']}
    def run(*cmd):
        p=subprocess.run(cmd,cwd=w,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if p.returncode:
            raise RuntimeError(p.stdout)
        return p.stdout
    assert 'f72c35b3f637c8c6571d353742168ab66cc22c00' in run(sdk/'lean','--version')
    if warm is None:
        sources(w)
    def bind(n):
        q=m[n]
        r=Path(*n.split('.')).with_suffix('.lean')
        dest=w/r
        dest.parent.mkdir(parents=True,exist_ok=True)
        parent=warm
        if parent is None and q['product']:
            package=product/'.lake/packages/Cli' if n.startswith('Cli.') else product
            link(package/r,dest)
            parent=package/'.lake/build/lib/lean'
        if warm is not None:
            link(warm/r,dest)
        assert digest(dest)==q['source'],n
        if parent is None:
            run(sdk/'lean','-DwarningAsError=true','-o',r.with_suffix('.olean'),r)
        else:
            for ext in q['facets']:
                link(parent/r.with_suffix(ext),dest.with_suffix(ext))
        assert {e:digest(dest.with_suffix(e)) for e in q['facets']}==q['facets'],n
        deps={}
        for p in map(Path,run(sdk/'lean','--deps',r).splitlines()):
            if p.is_relative_to(w):
                deps['.'.join(p.relative_to(w).with_suffix('').parts)]=digest(p)
            else:
                assert p.is_relative_to(sdk.parent/'lib/lean'),p
        assert deps==q['direct'],n
    g=TopologicalSorter({n:list(r['direct']) for n,r in m.items()})
    g.prepare()
    with ThreadPoolExecutor(max_workers=4) as workers:
        while g.is_active():
            ready=g.get_ready()
            list(workers.map(bind,ready))
            g.done(*ready)
    for n in ('OriginalFamily','VerifyCommand'):
        run(sdk/'leanchecker',n)
    return run

def controls(w,sdk,run):
    with tarfile.open(HERE.parent.parent.parent/'fixture-inputs.tar.gz') as arc:
        for n in ('linked','spare','split','file-prefix'):
            (w/(n+'.so')).write_bytes(arc.extractfile(n+'.so').read())
    a=bytearray((w/'file-prefix.so').read_bytes())
    base,=struct.unpack_from('<Q',a,32)
    step,count=struct.unpack_from('<HH',a,54)
    slot,=[k for k in range(base,base+step*count,step) if struct.unpack_from('<II6Q',a,k)==(1,6,0,0x120000,0x120000,4,1048576,65536)]
    struct.pack_into('<Q',a,slot+32,3)
    (w/'three.so').write_bytes(a)
    for name,rec in load(HERE/'controls.json.gz').items():
        p=Path(rec.get('original',w/(name+'.so')))
        if name=='bash' and not p.is_file():
            print('Bash omitted (historical store object unavailable)')
            continue
        assert digest(p)==rec['sourceSHA'],name
        dst=w/(name+'.normal')
        print(name,run(sdk/'lean','--run','VerifyCommand.lean',p,rec['request'],dst).strip(),flush=True)
        assert digest(dst)==rec['outputSHA'] and digest(p)==rec['sourceSHA'],name
    shutil.copyfile(HERE/'RoleCells.lean',w/'RoleCells.lean')
    names=['file-prefix.so','file-prefix.normal','three.so','three.normal']
    assert run(sdk/'lean','--run','RoleCells.lean',*names)==(HERE/'roles.log').read_text()
    print('two kernels and all cell observations passed',flush=True)

if __name__=='__main__':
    a=ArgumentParser(description=__doc__)
    a.add_argument('--sdk',type=Path,required=True)
    g=a.add_mutually_exclusive_group(required=True)
    g.add_argument('--product',type=Path)
    g.add_argument('--warm',type=Path)
    x=a.parse_args()
    with TemporaryDirectory(prefix='ordinary-block-') as work:
        w=Path(work);sdk=x.sdk.resolve()
        controls(w,sdk,graph(w,x.product.resolve() if x.product else None,sdk,x.warm.resolve() if x.warm else None))
