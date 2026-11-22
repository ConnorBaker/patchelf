"""Recheck the shared reader against the complete frozen joined parent."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
SELECT=HERE.parent/'selective-roster'
BASE=runpy.run_path(str(SELECT/'replay.py'))
G=BASE['G']
BEFORE=BASE['GRAPH']
ROOTS=G['ROOTS']
AUX=('OriginalReader','Select','Acquisition')
CHANGED={'Patchelf.Elf.ClassObjects','Patchelf.Elf.PackageObjectReads','ErasedObjects','ObjectReads','ObjectReadFrame','CacheNotes'}

def assemble(work,product,proof):
    lo,up=work/'lib',work/'proof'
    for n,r in BEFORE.items():
        src=G['source'](n,proof,product)
        dst=G['source'](n,up,lo)
        dst.parent.mkdir(parents=True,exist_ok=True)
        for ext,sha in {'.lean':r['source'],**r['facets']}.items():
            f=src.with_suffix(ext)
            assert G['digest'](f)==sha,(n,ext)
            shutil.copyfile(f,dst.with_suffix(ext))
    compare=runpy.run_path(str(HERE/'compare.py'))['source']
    (up/'ComparedReaders.lean').write_text(compare(lo,up))
    (work/'version').write_bytes(subprocess.check_output(['git','-C',HERE,'show','87ba100f8:version']))
    for n in AUX:
        src=SELECT/(n+'.lean')
        assert G['digest'](src)==json.loads((SELECT/'law-bindings.json').read_text())[n]['source'],n
        shutil.copyfile(src,up/src.name)
    for where,patch in ((lo,'product.patch'),(up,'proof.patch')):
        subprocess.run(['patch','-s','-p1','-i',HERE/patch],cwd=where,check=True)
    return up,lo

def rebuild(sdk,up,lo):
    graph=BEFORE.copy()
    graph.pop('ObjectRoster')
    old=graph['ObjectReadFrame']
    graph['ObjectReadFrame']={**old,'imports':[n if n!='ObjectRoster' else 'ObjectReads' for n in old['imports']]}
    dirty=CHANGED.copy()
    while True:
        added={n for n,r in graph.items() if dirty.intersection(r['imports'])}-dirty
        if not added:break
        dirty|=added
    env=G['environment'](sdk,up,lo)
    def compile_(n):
        f=G['source'](n,up,lo)
        wd=lo if f.is_relative_to(lo) else up
        leaf=f.relative_to(wd)
        subprocess.run([sdk/'lean','-j1','-DwarningAsError=true','-o',leaf.with_suffix('.olean'),leaf],cwd=wd,env=env,check=True)
    with ThreadPoolExecutor(6) as pool:
        while dirty:
            ready=sorted(n for n in dirty if dirty.isdisjoint(graph[n]['imports']))
            assert ready
            list(pool.map(compile_,ready))
            dirty.difference_update(ready)
    for n in (*AUX,'ComparedReaders'):compile_(n)

def check(sdk,up,lo,record=False):
    roots=(*ROOTS,'Acquisition','ComparedReaders')
    G['collect'].__globals__['ROOTS']=roots
    graph=G['collect'](sdk,up,lo)
    delta={n:r for n,r in graph.items() if r!=BEFORE.get(n)}
    counts={'Patchelf.Main':G['counts'](graph,('Patchelf.Main',)),
            'publication':G['counts'](graph,ROOTS),
            'intermediate':G['counts'](graph,('Patchelf.Main','CacheFileSource')),
            'withAcquisition':G['counts'](graph,(*ROOTS,'Acquisition')),
            'withLiteralComparison':G['counts'](graph,roots)}
    result=HERE/'bindings-delta.json.gz'
    if record:
        result.write_bytes(gzip.compress(json.dumps(delta,sort_keys=True,separators=(',',':')).encode(),mtime=0))
        (HERE/'cost.json').write_text(json.dumps(counts,indent=2)+'\n')
    else:
        assert delta==json.loads(gzip.decompress(result.read_bytes()))
        assert counts==json.loads((HERE/'cost.json').read_text())
    assert set(graph)==(set(BEFORE)-{'ObjectRoster'})|set(AUX)|{'ComparedReaders'}
    env=G['environment'](sdk,up,lo)
    for n in ['Acquisition','ComparedReaders','CachePublication']:
        subprocess.run([sdk/'leanchecker',n],env=env,cwd=up,check=True)
    audit=subprocess.check_output([sdk/'lean','-DwarningAsError=true',HERE/'ReaderAudit.lean'],env=env,cwd=up,text=True)
    if record:(HERE/'audit.log').write_text(audit)
    else:assert audit==(HERE/'audit.log').read_text()
    print(counts,flush=True)

def cases(sdk,up,lo):
    env=G['environment'](sdk,up,lo)
    cmd=[sys.executable,'-B',HERE.parent/'publication-review.py',sdk/'lean','--selective']
    output=subprocess.check_output(cmd,env=env,text=True)
    assert output==(HERE/'public-cases.log').read_text()
    cmd=[sys.executable,'-B',HERE.parent/'controls.py',sdk/'lean']
    returned=subprocess.check_output(cmd,env=env,text=True)
    assert [s.rstrip(' ') for s in returned.splitlines()]==(HERE.parent/'controls.log').read_text().splitlines()

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ('sdk','joined_product','joined_proof'):ap.add_argument(n,type=Path)
    a=ap.parse_args()
    with TemporaryDirectory(prefix='elf-shared-roster-') as tmp:
        up,lo=assemble(Path(tmp),a.joined_product.resolve(),a.joined_proof.resolve())
        sdk=a.sdk.resolve()
        rebuild(sdk,up,lo)
        check(sdk,up,lo)
        cases(sdk,up,lo)
