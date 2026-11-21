"""Rebuild the small two-pass source leaf against the sealed 0739 product prefix."""
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

sys.dont_write_bytecode = True
from alias import alias, dangling
from schedule import make, scalar

here = Path(__file__).resolve().parent
parent = here.parent
repo = Path(sp.check_output(['git','rev-parse','--show-toplevel'], cwd=here, text=True).strip())
if len(sys.argv) not in (4,5):
    raise SystemExit('usage: replay.py SDK_BIN PRODUCT_LEAN CONDA_LIB [INDEPENDENT_REPORT]')
sdk, product, libs = (Path(a).resolve() for a in sys.argv[1:4])
report = Path(sys.argv[4]).resolve() if len(sys.argv)==5 else None
lib = product/'.lake/build/lib/lean' if (product/'.lake').exists() else product
parents = json.loads(gzip.decompress((parent/'bindings.json.gz').read_bytes()))
expected = json.loads((here/'results.json').read_text())

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def git_blob(oid):
    return sp.check_output(['git','cat-file','blob',oid],cwd=repo,text=True)

spec = importlib.util.spec_from_file_location('first_schedule',parent/'schedule.py')
first = importlib.util.module_from_spec(spec)
spec.loader.exec_module(first)

with tempfile.TemporaryDirectory(prefix='pool-index-') as temp:
    d = Path(temp)
    env = os.environ | {'LEAN_PATH':f'{d}:{lib}','PATH':f"{sdk}:{os.environ['PATH']}"}
    def run(*args):
        return sp.check_output(args,cwd=d,env=env,text=True)
    def lean(*args):
        return run(sdk/'lean','-DwarningAsError=true',*args)
    graph = {}
    def record(name,source,where):
        mod = Path(*name.split('.'))
        deps = run(sdk/'lean','--deps',source).splitlines()
        binding = {str((r/Path(*n.split('.'))).with_suffix('.olean')): n for n in parents|expected['research'] for r in (d,lib)}
        direct = [binding[x] for x in deps if x in binding]
        unresolved = [x for x in deps if x not in binding and not Path(x).is_relative_to(sdk.parent)]
        if unresolved:
            raise ValueError((name,unresolved))
        return dict(direct=sorted(set(direct)),physical=len(source.read_text().splitlines()), sourceSHA=sha(source),
                    facets={ext:sha(f) for ext in ['.olean','.olean.private','.olean.server','.ir']
                            if (f:=(where/mod).with_suffix(ext)).is_file()})
    for name,row in parents.items():
        if name.startswith('Patchelf.'):
            source = product.joinpath(*name.split('.')).with_suffix('.lean')
            actual = record(name,source,lib)
            assert actual==row, (name,actual,row)
            graph[name]=actual
    product_src = (product/'Patchelf/Elf/MappedPathSet.lean').read_text()
    first.generate(product_src,d/'Schedule.lean')
    (d/'Symbols.lean').write_text(git_blob('cfb31c8a5d56a30571e7fef3395ae3bd4171a711')
        .replace('import ImportReadings','import Names').replace(' VersionSupport.PoolRecords','')
        .replace('((StringTable.mk pool).appendPathBytes text).bytes','(pool ++ text)')
        .replace('appends (StringTable.mk pool) text _ v hv','Research.ProductionInsertion.retained_pool_read pool text _ v hv'))
    (d/'IndexSchedule.lean').write_text(make(product_src))
    (d/'ScalarWord.lean').write_text(scalar(git_blob('c5d65fe974c413dff2176c2a0e26b1be07b16b23')))
    (d/'CountedPrefix.lean').write_text(git_blob('c18bb12d8dceda16490abde23036c4689c078144'))
    for name in ['Schedule','Link','Names','Symbols','Placed','Observer','World','Source','IndexSchedule',
                 'CountedPrefix','IndexByte','IndexInput','PrepFootprint','AppendIndex','IndexSource','ScalarWord','IndexScalar','IndexCases']:
        source=d/(name+'.lean')
        if not source.exists():
            shutil.copyfile((here if (here/source.name).is_file() else parent)/source.name,source)
        lean('-o',name+'.olean',source.name)
        graph[name] = record(name,source,d)
        want = expected['research'].get(name,parents.get(name))
        assert graph[name]==want,(name,graph[name],want)
    for root in ['IndexSource','IndexScalar','IndexCases']:
        run(sdk/'leanchecker',root)
    shutil.copyfile(here/'IndexAudit.lean',d/'IndexAudit.lean')
    audit = lean('IndexAudit.lean').strip()
    assert audit==expected['audit'],audit
    for root in ['Source','IndexSource','IndexScalar','IndexCases']:
        closure=set()
        def visit(n):
            if n not in closure:
                closure.add(n)
                for q in graph[n]['direct']:
                    visit(q)
        visit(root)
        cost=[len(closure),sum(graph[n]['physical'] for n in closure),sum(len(graph[n]['direct']) for n in closure)]
        assert cost==expected['closures'][root],cost
    zstd=libs/'libzstd.so.1.5.7'
    for case,v in expected['cases'].items():
        src=libs/v['input']
        if v['mode']=='dangling':
            src=d/case
            dangling(zstd,src)
        if 'lane' in v:
            src=d/case
            assert alias(zstd,src,v['lane'])==v['fixture']
        assert sha(src)==v['source']
        out=d/(case+'.out')
        obs=lean('--run','IndexCases.lean',v['mode'],src,out).strip()
        assert obs==v['observed'],(case,obs)
        assert (sha(out) if out.is_file() else None)==v['output'],case
        print(case,obs,flush=True)
    print(audit)
    if report is not None:
        run(sys.executable,'-B',here/'independent/observe.py','--sdk',sdk,'--upper',d,'--lower',lib,
            '--zstd',zstd,'--report',report)
        assert report.read_bytes()==(here/'independent/dangling.json').read_bytes(),report
