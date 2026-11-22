"""Rebind the compiler's affected reverse closure from the verified singleton build."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import shutil
import subprocess

HERE=Path(__file__).resolve().parent
ROOTS=('Patchelf.Main','SourceFile','CachePublication','SpellingFileSource')


def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def bind(sdk, product, parent, work):
    packet=json.loads(gzip.decompress((HERE.parent/'publication/bindings.json.gz').read_bytes()))
    mods=packet['modules']
    seeds={'Patchelf.Elf.PrivateNeededSpelling','StoredPriority'}
    affected=set(seeds)
    while True:
        extended=affected | {n for n,v in mods.items() if affected.intersection(v['imports'])}
        if extended==affected: break
        affected=extended
    work.mkdir(exist_ok=True, parents=True)
    if any(work.iterdir()):
        raise ValueError("replay needs an empty working directory")
    env=dict(os.environ, PATH=f"{sdk}:{os.environ['PATH']}", LEAN_PATH=str(work))
    for n,info in mods.items():
        stem=Path(*n.split('.'))
        src=next(s for p in (parent,product,product/'.lake/packages/Cli') if (s:=p/stem.with_suffix('.lean')).exists())
        assert sha(src)==info['source'],n
        file=work/stem.with_suffix('.lean')
        file.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(src,file)
        for ext,h in info['facets'].items():
            old=parent/stem.with_suffix(ext)
            assert sha(old)==h,old
            if n not in affected:
                target=work/stem.with_suffix(ext)
                if target.is_symlink():target.unlink()
                shutil.copyfile(old,target)
    subprocess.run(['patch','-sp2','-i',HERE/'group.patch'],cwd=work,check=True)
    subprocess.run(['patch','-sp1','-i',HERE/'priority.patch'],cwd=work,check=True)
    version=work.parent/'version'
    if version.exists():
        assert version.read_bytes()==(product.parent/'version').read_bytes()
    else:
        shutil.copyfile(product.parent/'version',version)
    names=sorted(affected)
    pending=set(names)
    def compile(n):
        stem=Path(*n.split('.'))
        subprocess.run([sdk/'lean','-j1','-DwarningAsError=true','-DmaxHeartbeats=200000',
                        '-o',stem.with_suffix('.olean'),stem.with_suffix('.lean')],cwd=work,env=env,check=True)
    with ThreadPoolExecutor(4) as pool:
        while pending:
            ready=sorted(n for n in pending if not pending.intersection(mods[n]['imports']))
            assert ready
            list(pool.map(compile,ready))
            pending.difference_update(ready)
    # Re-read actual dependencies rather than assuming the original imports survived.
    for n in names:
        stem=Path(*n.split('.'))
        path=work/stem.with_suffix('.lean')
        deps=subprocess.check_output([sdk/'lean','--deps',path],cwd=work,env=env,text=True)
        actual=sorted({'.'.join(p.relative_to(work).with_suffix('').parts) for s in deps.splitlines()
                       if (p:=Path(s)).is_relative_to(work)})
        assert actual==mods[n]['imports'],(n,actual,mods[n]['imports'])
    print('reverse affected',len(names),flush=True)
    shutil.copyfile(HERE/'Audit.lean',work/'GroupAudit.lean')
    audit=subprocess.check_output([sdk/'lean','-j1','-DwarningAsError=true','-o','GroupAudit.olean','GroupAudit.lean'],
                                  cwd=work,env=env)
    assert audit==(HERE/'audit.log').read_bytes()
    subprocess.run([sdk/'leanchecker','--fresh','GroupAudit'],cwd=work,env=env,check=True)
    out={n:dict(source=sha(work/Path(*n.split('.')).with_suffix('.lean')),
                facets={ext:sha(work/Path(*n.split('.')).with_suffix(ext)) for ext in mods[n]['facets']},
                lines=len((work/Path(*n.split('.')).with_suffix('.lean')).read_bytes().splitlines()))
         for n in names}
    return dict(inherited=len(mods)-len(names), changed=out, cumulative_lines=sum(
        out.get(n,v)['lines'] for n,v in mods.items()))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for a in ('sdk','product','parent','work','record'):p.add_argument(a,type=Path)
    args=p.parse_args()
    record=bind(*(v.resolve() for v in (args.sdk,args.product,args.parent,args.work)))
    expected=json.loads(gzip.decompress((HERE/'bindings-delta.json.gz').read_bytes()))
    assert record==expected, 'recompiled source, facet or line binding differs'
    args.record.write_text(json.dumps(record,sort_keys=True,indent=2)+'\n')
