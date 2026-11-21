"""Rebuild the joint one-write source certificate on a verified normal lower; no editor build."""
import argparse
import difflib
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
from generate import code, owners, readability
from watch import absent, ordered_shadow, shadow, watch

here = Path(__file__).resolve().parent
shared = here.parent.parent/'pool-source'
mapped = here.parent/'mapped-rows'
expected = json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))

def load(path):
    spec = importlib.util.spec_from_file_location('receipt_'+path.parent.name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def verify(name, src, lib):
    rec = expected[name]
    assert sha(src)==rec['sourceSHA'], (name,'source')
    base = lib.joinpath(*name.split('.'))
    for ext,h in rec['facets'].items():
        assert sha(base.with_suffix(ext))==h, (name,ext)

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('sdk',type=Path)
p.add_argument('product',type=Path,help='original source and authentic native interfaces, flat or Lake')
p.add_argument('--physical-rows',type=Path,metavar='REPORT_DIR',help='also certify the singleton row fields and save their receipt')
p.add_argument('--object-support',nargs='*',metavar='CASE',help='also check the original object-support certificate; defaults to all cases')
p.add_argument('--cases',nargs='*',default=['z','zstd','dup','dup-last','watch0','watch7','absent0','absent1','ordered','ordered-equal','ordered-changed'])
a=p.parse_args()
sdk,product = a.sdk.resolve(),a.product.resolve()
lib=product/'.lake/build/lib/lean' if (product/'.lake/build/lib/lean').exists() else product
repo=Path(sp.check_output(['git','rev-parse','--show-toplevel'],cwd=here,text=True).strip())
def blob(oid):
    return sp.check_output(['git','cat-file','blob',oid],cwd=repo,text=True)
with tempfile.TemporaryDirectory(prefix='onewrite-verified-') as temp:
    d=Path(temp)
    env=os.environ|{'LEAN_PATH':f'{d}:{lib}','PATH':f"{sdk}:{os.environ['PATH']}"}
    def lean(*args,check=True):
        return sp.run([sdk/'lean','-DwarningAsError=true',*args],cwd=d,env=env,text=True,
                      stdout=sp.PIPE,stderr=sp.STDOUT,check=check)
    for n in expected:
        if n.startswith('Patchelf.'):
            verify(n,product.joinpath(*n.split('.')).with_suffix('.lean'),lib)
    original=(product/'Patchelf/Elf/MappedPathSet.lean').read_text()
    parts=code(original)
    merged=parts[-1]
    rel='lean/Patchelf/Elf/MappedPathSet.lean'
    patch=''.join(difflib.unified_diff(original.splitlines(True),merged.splitlines(True),'a/'+rel,'b/'+rel))
    assert patch==(here/'single.patch').read_text()
    assert hashlib.sha256(merged.encode()).hexdigest()=='eeca14fa1b21b7ed4916d92da9fdb87d8020460f8fe01bb273700edb4f8ab8d7'
    (d/'Single.lean').write_text('import Patchelf.Elf.MappedPathSet\nopen Patchelf Elf ClassView StoredNeeded\nnamespace Patchelf.Elf.ClassView.MappedPathSet.Single\n'+''.join(parts[:2])+'end Patchelf.Elf.ClassView.MappedPathSet.Single\n')
    (d/'Owners.lean').write_text(owners(original))
    (d/'Readable.lean').write_text(readability(blob('f52fd69c4e99a8f6c4a2d9645f47def3f58abe97')))
    (d/'Symbols.lean').write_text(blob('cfb31c8a5d56a30571e7fef3395ae3bd4171a711').replace('import ImportReadings','import Names')
        .replace(' VersionSupport.PoolRecords','').replace('((StringTable.mk pool).appendPathBytes text).bytes','(pool ++ text)')
        .replace('appends (StringTable.mk pool) text _ v hv','Research.ProductionInsertion.retained_pool_read pool text _ v hv'))
    load(shared/'schedule.py').generate(original,d/'Schedule.lean')
    (d/'IndexSchedule.lean').write_text(load(shared/'index/schedule.py').make(original))
    built={n for n in expected if n.startswith('Patchelf.')}
    while len(built)<len(expected):
        remaining=[n for n,r in expected.items() if n not in built and set(r['direct'])<=built]
        assert remaining, 'cycle or missing module'
        for n in remaining:
            src=d/(n+'.lean')
            if not src.exists():
                source=next(p/src.name for p in (here,mapped,shared,shared/'index') if (p/src.name).is_file())
                shutil.copyfile(source,src)
            lean('-o',n+'.olean',src.name)
            verify(n,src,d)
            roots={str((lib if k.startswith('Patchelf.') else d).joinpath(*k.split('.')).with_suffix('.olean')):k for k in expected}
            deps=[x for x in lean('--deps',src.name).stdout.splitlines() if not Path(x).is_relative_to(sdk.parent)]
            assert sorted(roots[x] for x in deps)==expected[n]['direct'], n
            built.add(n)
    for n in ['Joint','JointCases','Compare']:
        sp.run([sdk/'leanchecker',n],cwd=d,env=env,check=True)
    cases=dict(load(here.parent/'check.py').cases())
    cases.update(watch0=watch(cases['dup-last'],0),watch7=watch(cases['dup-last'],7),
                 absent0=absent(cases['z'],False),absent1=absent(cases['z'],True),
                 ordered=ordered_shadow(cases['z']),shadow=shadow(cases['z']))
    alternate=load(mapped/'alternate.py').alternate
    for base,prefix in [('shadow',''),('ordered','ordered-')]:
        for suffix,changed in [('equal',False),('changed',True)]:
            cases[prefix+suffix]=alternate(cases[base],changed)
    controls=json.loads((here/'controls.json').read_text())
    for n in a.cases:
        src=d/n;out=d/(n+'.out')
        src.write_bytes(cases[n])
        assert sha(src)==controls[n]['source']
        run=lean('--run','JointCases.lean',src,out,check=False)
        if 'out' in controls[n]:
            assert run.returncode==0 and sha(out)==controls[n]['out'],(n,run.stdout)
        else:
            assert run.returncode!=0 and not out.exists() and controls[n]['error'] in run.stdout,(n,run.stdout)
        print(n,run.stdout.strip(),flush=True)
    if a.physical_rows:
        sp.run([sys.executable,'-B',here.parent/'physical-rows/replay.py','--sdk',sdk,
                '--upper',d,'--lower',lib,'--report',a.physical_rows.resolve()],check=True)
    if a.object_support is not None:
        sp.run([sys.executable,'-B',here.parent/'object-support/replay.py','--sdk',sdk,'--upper',d,
                '--lower',lib,'--product-source',product,*(['--cases',*a.object_support] if a.object_support else [])],check=True)
