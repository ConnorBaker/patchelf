"""Rebuild the stopped-row source reverse or verify a previously built candidate."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
import runpy
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('sdk',type=Path,help='Lean 4.29.1 bin directory')
p.add_argument('version',type=Path,help='the product version file')
p.add_argument('parents',type=Path,nargs='+',help='flat proof and product tiers, in precedence order')
p.add_argument('--existing',type=Path,help='verify this complete candidate instead of rebuilding its reverse')
args=p.parse_args()
sdk=args.sdk.resolve()
with gzip.open(HERE/'bindings.json.gz') as f:
    records=json.load(f)
a,b=records['final-parent'],records['joined']
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def validate(tiers,graph):
    sources={}
    for n,r in graph.items():
        rel=Path(*n.split('.'))
        for ext,digest in [('.lean',r['source']),*r['facets'].items()]:
            f=next(t/rel.with_suffix(ext) for t in tiers if (t/rel.with_suffix(ext)).is_file())
            assert sha(f)==digest,(n,ext,f)
            if ext=='.lean':sources[n]=f
    return sources
def bindings(w,env):
    def one(n):
        rel=Path(*n.split('.')).with_suffix('.lean')
        paths=subprocess.check_output([sdk/'lean','--deps',rel],cwd=w,env=env,text=True).splitlines()
        edges=sorted({'.'.join(Path(x).relative_to(w).with_suffix('').parts) for x in paths if Path(x).is_relative_to(w)})
        assert edges==b[n]['direct'],(n,edges)
    with concurrent.futures.ThreadPoolExecutor(5) as pool:list(pool.map(one,b))
parents=[x.resolve() for x in args.parents]
sources=validate(parents,a)
frozen=(HERE/'Equivalent.lean').read_text()
source=sources['Patchelf.Elf.ClassView'].read_text()
body=source[source.index('def Format.rows'):source.index('def stringRefTag')]
assert body.replace('def Format.rows','def frozenRows') in frozen
source=sources['Patchelf.Elf.ClassPlacement'].read_text()
start=source.index('def View.activeRuntimeRows')
body=source[start:source.index('/-- The active PHT can have two physical origins,',start)]
assert body.replace('def View.activeRuntimeRows','def frozenRuntime').replace('f.rows bs area','frozenRows f bs area') in frozen

with tempfile.TemporaryDirectory(prefix='stopped-rows-') as tmp:
    d=Path(tmp); env=dict(os.environ,PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    changed={n for n in b if a[n]['source']!=b[n]['source']}
    while (rev:=changed|{n for n in b if set(b[n]['direct'])&changed})!=changed:changed=rev
    if args.existing:
        w=args.existing.resolve();env['LEAN_PATH']=str(w)
    else:
        w=d/'flat';w.mkdir();shutil.copyfile(args.version,d/'version')
        env['LEAN_PATH']=str(w)
        for n,src in sources.items():
            rel=Path(*n.split('.'));dest=(w/rel).with_suffix('.lean');dest.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(src,dest)
            if n in changed:continue
            for ext in a[n]['facets']:
                f=next(t/rel.with_suffix(ext) for t in parents if (t/rel.with_suffix(ext)).is_file())
                shutil.copyfile(f,(w/rel).with_suffix(ext))
        subprocess.run(['patch','-sp1','-i',HERE/'shared.patch'],cwd=w,check=True)
        def build(n):
            stem=Path(*n.split('.'))
            subprocess.run([sdk/'lean','-DwarningAsError=true','-o',stem.with_suffix('.olean'),stem.with_suffix('.lean')],cwd=w,env=env,check=True)
        pending=set(changed)
        while pending:
            ready=sorted(n for n in pending if not set(b[n]['direct'])&pending)
            assert ready
            with concurrent.futures.ThreadPoolExecutor(5) as pool:list(pool.map(build,ready))
            pending.difference_update(ready)
    validate([w],b);bindings(w,env)
    shutil.copyfile(HERE/'Equivalent.lean',d/'Equivalent.lean')
    subprocess.run([sdk/'lean','-DwarningAsError=true','-o','Equivalent.olean','Equivalent.lean'],cwd=d,env=env,check=True)
    env['LEAN_PATH']=os.pathsep.join([str(d),str(w)])
    for n in ['Equivalent','Patchelf.Main','FileResult']:
        subprocess.run([sdk/'leanchecker','--fresh',n],cwd=d,env=env,check=True)
    controls=runpy.run_path(str(HERE/'controls.py'));files=d/'inputs';controls['fixtures'](files)
    controls['exercise'](sdk/'lean',w,files)
    print(len(changed),'reverse modules;',len(b),'bound modules;',sum(x['physical'] for x in b.values()),'physical lines')
