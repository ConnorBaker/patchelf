"""Re-elaborate the source proofs against the recorded flat VM product."""
import argparse,gzip,json,runpy,shutil,subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
FILE=HERE.parents[1]
ROOT=FILE.parents[4]
G=runpy.run_path(str(HERE/'graph.py'))
GRAPH=json.loads(gzip.decompress((HERE/'bindings.json.gz').read_bytes()))
PRODUCT=G['product'](HERE.parent)
ORDERED=runpy.run_path(str(FILE/'source-proof/ordered-choices/replay.py'))
HIST=ROOT/'research/production-cli-parity/installed-nix-version-needs/cache-bearing-original'
def sources(up,lo):
    ORDERED['BASE']['materialize'](up)
    ORDERED['apply'](up,FILE/'source-proof/reader-import/frame.patch')
    ORDERED['WORD']['install'](up)
    shutil.copyfile(FILE/'source-proof/ordered-choices/OrderedOffers.lean',up/'OrderedOffers.lean')
    phase=json.loads(gzip.decompress((HIST/'closure.json.gz').read_bytes()))
    for n in set(GRAPH)-PRODUCT.keys():
        f=G['source'](n,up,lo)
        if (HERE/f.name).exists():
            shutil.copyfile(HERE/f.name,f)
        elif n in ('ErasedObjects','ObjectReads'):
            shutil.copyfile(HERE.parent/'erased-objects'/f.name,f)
        elif n == 'Patchelf.Elf.DynamicReadCongr':
            shutil.copyfile(FILE/'source-proof/reader-import/DynamicReadCongr.lean',f)
        elif n == 'Patchelf.Elf.ClassViewFrame':
            origin=ROOT/'research/production-cli-parity/strtab-abi-boundaries/first-spelling/guarded/role-policy/joint-a2ff/source-stage/mapped-some-ba409/stored-runtime/Patchelf/Elf/ClassViewFrame.lean'
            shutil.copyfile(origin,f)
        elif n in phase and phase[n]['category']=='new' and not f.is_file():
            shutil.copyfile(HIST/f.name,f)
            if n == 'CacheProjection':
                f.write_bytes(b'import NoteMemoryView\n'+f.read_bytes())
        assert G['digest'](f)==GRAPH[n]['source'],n

def regenerated(d):
    parent=runpy.run_path(str(HERE.parent/'controls.py'))
    base=parent['COMMON']
    pin='fcecbbb90c6d4bfa78cd845ff32135946fcaf1134fa868054aee15e349e42fd8'
    archive=Path.home()/'.cache/patchelf-research/verified-native'/pin/'patchelf.zst'
    tool=d/'build-cache-patchelf'
    subprocess.run(['zstd','-dq',archive,'-o',tool],check=True)
    assert G['digest'](tool)==pin
    tool.chmod(0o700)
    base['fixtures'](ROOT,d)
    watch,late,early,bad=[d/n for n in ('watch','late','early','late-note')]
    subprocess.run([tool,'--build-resolution-cache','--output',late,watch],cwd=d,check=True)
    early.write_bytes(base['permute'](late.read_bytes()))
    bad.write_bytes(parent['note_owner'](late))
    found=[early,late,watch,bad]
    assert {G['digest'](f) for f in found}==json.loads((HERE/'cases.json').read_text()).keys()
    return found

def verify(sdk,product,d,caseFiles):
    up,lo=d/'upper',d/'lib'
    up.mkdir()
    for n,r in PRODUCT.items():
        f=G['path'](n)
        (lo/f).parent.mkdir(exist_ok=True,parents=True)
        for ext,h in {'.lean':r['source'],**r['facets']}.items():
            src=(product/f).with_suffix(ext)
            assert G['digest'](src)==h,n
            shutil.copyfile(src,(lo/f).with_suffix(ext))
    sources(up,lo)
    env=G['environment'](sdk,up,lo)
    def compile_module(n):
        wd=lo if n.startswith('Patchelf.') else up
        f=G['path'](n)
        cmd=[sdk/'lean','-j1','-DwarningAsError=true','-o',f.with_suffix('.olean'),f]
        subprocess.run(cmd,cwd=wd,env=env,check=True)
        assert all(G['digest']((wd/f).with_suffix(ext))==h for ext,h in GRAPH[n]['facets'].items()),n
    pending=set(GRAPH)-PRODUCT.keys()
    with ThreadPoolExecutor(4) as pool:
        while pending:
            ready=sorted(n for n in pending if pending.isdisjoint(GRAPH[n]['imports']))
            assert ready
            list(pool.map(compile_module,ready))
            pending.difference_update(ready)
    assert G['collect'](sdk,up,lo)==GRAPH
    for n in ('CacheFileSource','CachePublication'):
        subprocess.run([sdk/'leanchecker','--fresh',n],env=env,cwd=up,check=True)
    audit=subprocess.check_output([sdk/'lean','-DwarningAsError=true','--run',HERE/'Audit.lean'],cwd=up,env=env,text=True)
    assert audit==(HERE/'audit.log').read_text()
    for case in caseFiles or regenerated(d):
        wanted=json.loads((HERE/'cases.json').read_text())[G['digest'](case)]
        for runner in ('CacheCommandCase','RegisteredCase'):
            out=d/(case.name+'.'+runner)
            r=subprocess.run([sdk/'lean','-DwarningAsError=true','--run',HERE/(runner+'.lean'),case,out],cwd=up,env=env,capture_output=True,text=True)
            assert [r.returncode,(r.stdout+r.stderr).strip(),G['digest'](out) if out.exists() else None]==wanted[runner],(case,runner,r.stderr)
    return G['counts'](GRAPH,G['ROOTS'])
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sdk',type=Path)
    p.add_argument('flat_product',type=Path)
    p.add_argument('cases',nargs='*',type=Path)
    a=p.parse_args()
    with TemporaryDirectory(prefix='cache-file-proof-') as t:
        print(verify(a.sdk.resolve(),a.flat_product.resolve(),Path(t),[f.resolve() for f in a.cases]))
