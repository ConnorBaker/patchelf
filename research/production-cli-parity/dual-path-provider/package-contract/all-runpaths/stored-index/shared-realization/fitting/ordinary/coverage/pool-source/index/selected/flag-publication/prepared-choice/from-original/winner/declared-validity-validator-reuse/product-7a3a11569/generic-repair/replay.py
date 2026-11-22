"""Replay all three version-placement interfaces without building another executable."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
TRANSPORT=HERE.parent/'proof-transport'
REPO=next(p for p in HERE.parents if (p/'research/current-plan.json').is_file())
sys.path.insert(0,str(TRANSPORT))
from sources import prepare
from measure import source_path,sha
sys.path.insert(0,str(HERE))
from controls import inputs,finite

PARENT='cd612d0a3b151184e41a2d0fc1369b9d48d44d43'
SELECTED='e464177c073e47266f97b71b8ed4e8a1efbe2530'
AFFECTED=['Patchelf.Elf.PathVersionPlacement','Patchelf.CLI.PathOccurrences','PreferredValid']
FLAGS=['-DwarningAsError=true','-DmaxHeartbeats=200000']

def blob(rev,path):
    return subprocess.check_output(['git','-C',REPO,'show',rev+':'+str(path)])

def copy(src,dst):
    dst.parent.mkdir(parents=True,exist_ok=True)
    try:os.link(src.resolve(),dst)
    except OSError:shutil.copyfile(src,dst)

def invoke(stage,sdk,*args,extra=None):
    env=os.environ|{'LEAN_PATH':str(stage) if extra is None else str(extra)+':'+str(stage),'PATH':str(sdk)+':'+os.environ['PATH']}
    return subprocess.check_output(args,cwd=stage,env=env,text=True,stderr=subprocess.STDOUT)

def build(stage,sdk,graph,normal,work):
    setupdir=work/(stage.name+'-setup');setupdir.mkdir()
    def compile(n):
        f=source_path(n);p=stage/f;r=graph[n]
        assert sha(p)==r['sourceSHA'],n
        deps=[Path(x) for x in invoke(stage,sdk,sdk/'lean','--deps',f).splitlines() if not Path(x).is_relative_to(sdk.parent)]
        names=['.'.join(x.relative_to(stage).with_suffix('').parts) for x in deps]
        assert names==r['direct'],(n,names,r['direct'])
        for d,file in zip(names,deps):assert sha(file)==graph[d]['facets']['.olean'],(n,d)
        flags=[]
        if n in normal:
            config=dict(normal[n]['setup'])
            config['importArts']={k:[str((stage/source_path(k)).with_suffix(next(e for e in graph[k]['facets'] if a.endswith(e)))) for a in arts] for k,arts in config['importArts'].items()}
            setup=setupdir/(n+'.json');setup.write_text(json.dumps(config));flags=['--setup',setup]
        if not p.with_suffix('.olean').is_file():
            invoke(stage,sdk,sdk/'lean',*FLAGS,*flags,'-o',f.with_suffix('.olean'),f)
        for ext,h in r['facets'].items():assert sha(p.with_suffix(ext))==h,(n,ext)
    done=set()
    with ThreadPoolExecutor(4) as pool:
        while len(done)<len(graph):
            ready=sorted(n for n,r in graph.items() if n not in done and set(r['direct'])<=done)
            assert ready
            list(pool.map(compile,ready));done.update(ready)

def recover(work,donor,baseline,graphs,normal):
    manifest=json.loads(gzip.decompress((TRANSPORT/'bindings.json.gz').read_bytes()))
    modes=manifest['sources'];index=modes['structural']|{k:v for k,v in modes['class'].items() if k not in modes['structural']}
    stage=work/'base';stage.mkdir()
    (work/'version').write_bytes(blob(PARENT,'version'))
    for n,r in graphs['base'].items():
        if n not in normal:continue
        f=source_path(n)
        for ext,h in {'.lean':r['sourceSHA'],**r['facets']}.items():
            file=(donor/f).with_suffix(ext);assert sha(file)==h,(n,ext);copy(file,(stage/f).with_suffix(ext))
    roots=work/'sources';roots.mkdir();(roots/'lib').symlink_to(stage);prepare(roots)
    for n,r in graphs['base'].items():
        f=source_path(n)
        if n in normal:continue
        p=stage/f;p.parent.mkdir(exist_ok=True,parents=True)
        if index[n]=='lib':p.write_bytes(blob(PARENT,Path('lean')/f))
        else:copy(roots/index[n]/f,p)
        if baseline:
            for ext,h in r['facets'].items():
                from_=(baseline/f).with_suffix(ext);assert sha(from_)==h,(n,ext)
                copy(from_,p.with_suffix(ext))
    return stage

def candidate(work,kind,base,before,after):
    stage=work/kind;stage.mkdir()
    dirty=set(AFFECTED)
    while more := {n for n,r in before.items() if set(r["direct"]) & dirty} - dirty:
        dirty.update(more)
    for n,r in after.items():
        f=source_path(n);src=base/f;dest=stage/f
        if n in AFFECTED:
            dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dest)
        else:copy(src,dest)
        if r['facets']==before[n]['facets'] and n not in dirty:
            for ext in r['facets']:copy(src.with_suffix(ext),dest.with_suffix(ext))
    subprocess.run(['patch','-p0','--quiet','-i',HERE/(kind+'.patch')],cwd=stage,check=True)
    if kind=='joined':
        for n in AFFECTED[:2]:
            f=source_path(n);assert (stage/f).read_bytes()==blob(SELECTED,Path('lean')/f)
    return stage

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sdk',type=Path);p.add_argument('--product',required=True,type=Path)
    p.add_argument('--baseline-research',type=Path,help='optional exact flattened 7a research interfaces')
    p.add_argument('--only-selected',action='store_true')
    p.add_argument('--views',action='store_true',help='rebind each prior trailer, inline and stored verification view')
    a=p.parse_args();sdk=a.sdk.resolve()
    original=json.loads(gzip.decompress((HERE.parent/'main.json.gz').read_bytes()))
    assert sha(sdk/'lean')==original['sdk']['lean']
    graphs=json.loads(gzip.decompress((HERE/'bindings.json.gz').read_bytes()))
    with TemporaryDirectory(prefix='version-repair-') as tmp:
        work=Path(tmp);base=recover(work,a.product,a.baseline_research,graphs,original['modules'])
        build(base,sdk,graphs['base'],original['modules'],work)
        data=inputs(work,REPO);expect=json.loads((HERE/'controls.json').read_text())
        for kind in (['base','joined'] if a.only_selected else ['base','trial','direct','joined']):
            stage=base if kind=='base' else candidate(work,kind,base,graphs['base'],graphs[kind])
            if kind!='base':build(stage,sdk,graphs[kind],original['modules'],work)
            assert finite(kind,stage,sdk,work,data,HERE)==expect,kind
            from emitted import compare
            assert compare(stage,kind,sdk,work)==json.loads((HERE/'emitted.json').read_text())[kind],kind
        assert 'callback 37' in invoke(stage,sdk,sdk/'lean',*FLAGS,'--run',HERE/'Opaque.lean',data/'tail-different.so')
        checks(stage,sdk,work)
        if a.views:
            from views import extra
            registry=json.loads(gzip.decompress((TRANSPORT/'bindings.json.gz').read_bytes()))
            assert extra(work,work/'sources',stage,sdk,registry,graphs['joined'])==json.loads((HERE/'views.json').read_text())
        print('source, facets, direct imports, three files, public outputs and declaration audits passed')

def checks(stage,sdk,work):
    old=blob(PARENT,'lean/Patchelf/Elf/PathVersionPlacement.lean').decode()
    old=old[old.index('def repair ('):old.index('\nend Patchelf')]
    old=old.replace('def repair (','def rawRepair (',1).replace('def clearVersions (','def rawClear (',1)
    old=old.replace(':= repair src source ordinary accept clear',':= rawRepair src source ordinary accept clear')
    prefix='module\npublic import Patchelf.Elf.PathVersionPlacement\n@[expose] public section\nnamespace Patchelf.Elf.ClassView.PathVersionPlacement\nopen StoredNeeded\nnamespace Before\n'
    (work/'OldSource.lean').write_text(prefix+old+'\nend Before\nend Patchelf.Elf.ClassView.PathVersionPlacement\n')
    invoke(stage,sdk,sdk/'lean',*FLAGS,'-R',work,'-o',work/'OldSource.olean',work/'OldSource.lean',extra=work)
    copy(HERE/'Compatibility.lean',work/'Compatibility.lean')
    invoke(stage,sdk,sdk/'lean',*FLAGS,'-R',work,'-o',work/'Compatibility.olean',work/'Compatibility.lean',extra=work)
    from audit import audit
    got=audit(stage,sdk,work,work)
    assert got==json.loads((HERE/'audit.json').read_text())
if __name__=='__main__':
    main()
