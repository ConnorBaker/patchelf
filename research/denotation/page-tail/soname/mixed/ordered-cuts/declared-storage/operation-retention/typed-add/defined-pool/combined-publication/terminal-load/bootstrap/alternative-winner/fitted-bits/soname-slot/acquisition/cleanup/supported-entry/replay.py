"""Replay against the verified 9bb VM from ../..'s --cleanup replay."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse, gzip, hashlib, json, os, re, runpy, shutil, subprocess, tempfile
P=Path(__file__).resolve().parent
G=next(p for p in P.parents if p.name=="research")
R=G.parent
BASE="9bb86b93a57cb3179bc84ab0610821fc613afc47"
OLD=G/"production-cli-parity/strtab-abi-boundaries/first-spelling/guarded/role-policy/joint-a2ff/source-stage/mapped-some-ba409/stored-runtime"
HIST=G/"denotation/page-tail/soname/mixed/ordered-cuts/declared-storage/operation-retention/typed-add/defined-pool/combined-publication/terminal-load/bootstrap/alternative-winner/fitted-bits/ordinary-source"
PROOF=["ProgramBacking","AllocationBacking","NoteMemoryView","MappedElection","SonameProjection","SonameRelocations","StoredProjection","Stored","EntryCore","Recorded","Correspondence","Registration","RegisteredSource","Original"]
EXT=[".olean",".olean.private",".olean.server",".ir"]
def sha(data):return hashlib.sha256(data).hexdigest()
def four(lib,n):return {e:sha((lib/(n.replace(".","/")+e)).read_bytes()) for e in EXT if (lib/(n.replace(".","/")+e)).is_file()}
def git(repo,*args):return subprocess.check_output(["git","-C",repo,*args])
def paths(ledger):
    return {n:Path(n.replace(".","/")+".lean") for n in ledger}
def historical(work):
    index={r['module']:r for r in json.loads((OLD/'modules.json').read_text())}
    for n in PROOF:
        if n=='EntryCore':source=HIST/(n+".lean");text=source.read_text()
        elif (P/(n+".lean")).exists():text=(P/(n+".lean")).read_text()
        else:
            m=index[n];source=(OLD if m['root']=='here' else R)/m['path']
            assert sha(source.read_bytes())==m['sha256']
            text="\n".join(s for s in source.read_text().split("\n") if not s.startswith(("set_option maxHeartbeats","set_option maxRecDepth")))
            if n=='SonameProjection':
                text=text[:text.index('def predicted')]+text[text.index('theorem program_field'):text.index('theorem section_same')]+'end Patchelf.Research.Soname\n'
            if n=='SonameRelocations':text=text[:text.index('def qualifyRelocations')]+'end Patchelf.Research.Soname\n'
            if n in ['MappedElection','SonameProjection','SonameRelocations','StoredProjection']:
                text=text.replace('import Patchelf.Elf.ClassViewFrame','import Patchelf.Elf.SourceInsertion.Frame').replace('import Relocations','import Patchelf.Elf.SourceInsertion.Relocations').replace('import Patchelf.Elf.ClassDynamicReadback','import Patchelf.Elf.SourceInsertion.RowDecoder').replace('DynamicRows.decode_rows','CompactProof.decode_rows')
        (work/(n+'.lean')).write_text(text)
def verify(sdk,lower,work,packages=False):
    ref=json.loads(gzip.decompress((P/'bindings.json.gz').read_bytes()))
    assert sha((sdk/'lean').read_bytes())==ref['lean']
    for n,h in ref['parent'].items():assert four(lower,n)==h,n
    lib=work/'lib';lib.mkdir(); pm=paths(ref['main']);src=work/'lean';src.mkdir()
    for n,p in pm.items():
        target=src/p
        if n.startswith('Patchelf.'):
            target.parent.mkdir(exist_ok=True,parents=True);target.write_bytes(git(R,'show',BASE+':lean/'+str(p)))
        for ext in EXT:
            out=lib/(n.replace('.','/')+ext)
            out.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(lower/(n.replace('.','/')+ext),out)
    (work/'version').write_bytes(git(R,'show',BASE+':version'))
    subprocess.run(["patch","-p1","-i",str(P/'product.patch')],cwd=work,check=True,stdout=subprocess.DEVNULL)
    env=os.environ|{'LEAN_PATH':str(lib),'PATH':str(sdk)+':'+os.environ['PATH']}
    def run(*args,where=src):
        return subprocess.check_output([str(args[0]),*args[1:]],cwd=where,env=env,stderr=subprocess.STDOUT).decode()
    def compile(n,f,where):
        return run(sdk/'lean','-DwarningAsError=true','-o',lib/(n.replace('.','/')+'.olean'),f,where=where)
    todo=set(ref['changed'])
    while todo:
        ready=sorted(n for n in todo if not set(ref['main'][n]['direct'])&todo)
        assert ready
        with ThreadPoolExecutor(3) as ex:list(ex.map(lambda n:compile(n,pm[n],src),ready))
        todo-=set(ready)
    for n,r in ref['main'].items():
        if n.startswith('Patchelf.'):
            assert sha((src/pm[n]).read_bytes())==r['source'],n
            dep=run(sdk/'lean','--deps',pm[n]).splitlines()
            observed=sorted(Path(x).relative_to(lib).as_posix()[:-6].replace('/','.') for x in dep if Path(x).is_relative_to(lib))
            assert observed==r['direct'],(n,observed,r['direct'])
        assert four(lib,n)==r['facets'],n
    historical(work)
    for n in PROOF:
        f=work/(n+'.lean')
        assert sha(f.read_bytes())==ref['proof'][n]['source'],n
        dep=run(sdk/'lean','--deps',f.name,where=work).splitlines()
        observed=sorted(Path(x).relative_to(lib).as_posix()[:-6].replace('/','.') for x in dep if Path(x).is_relative_to(lib))
        assert observed==ref['proof'][n]['direct'],(n,observed)
        compile(n,f.name,work)
        assert four(lib,n)==ref['proof'][n]['facets'],n
    run(sdk/'leanchecker','--fresh','Original',where=work)
    shutil.copyfile(P/'Audit.lean',work/'Audit.lean')
    audit=run(sdk/'lean','-DwarningAsError=true','Audit.lean',where=work).strip()
    w=work/'fixtures';w.mkdir();cases=runpy.run_path(str(P/'cases.py'));cases['create'](w)
    blocks={
      'cases':cases['run'](sdk,lib,w),
      'phase':runpy.run_path(str(P/'Shifted.py'))['run'](sdk,env,w),
      'family':runpy.run_path(str(P/'family.py'))['run'](env,sdk,w),
      'original':[run(sdk/'lean','--run','Original.lean',w/f'watch-{i}',where=work) for i in [8,16]]}
    expected=json.loads(gzip.decompress((P/'outcomes.json.gz').read_bytes()))
    assert audit==expected['audit']
    if packages:
        extra=work/'packages';extra.mkdir()
        blocks['packages']=runpy.run_path(str(P/'packages.py'))['run'](sdk,lib,extra)
    for k,v in blocks.items():assert v==expected[k],k
    print(f"Verified {len(pm)} Main modules, {len(PROOF)} jointly bound research modules, original qualification, {len(blocks['cases'])} ordinary cases and {len(blocks['family'])} mask variants.")
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('sdk',type=Path);ap.add_argument('lower',type=Path);ap.add_argument('--packages',action='store_true');opts=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='registered-cleanup-') as d:verify(opts.sdk.resolve(),opts.lower.resolve(),Path(d),opts.packages)
