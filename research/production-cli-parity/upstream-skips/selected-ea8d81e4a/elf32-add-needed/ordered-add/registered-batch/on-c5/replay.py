"""Rebuild selected source dependencies and their exact certified command clients."""
from pathlib import Path
import argparse,gzip,hashlib,io,json,os,shutil,subprocess as sp,sys,tarfile,tempfile
args=argparse.ArgumentParser(description=__doc__);args.add_argument('lower',type=Path);args.add_argument('sdk',type=Path);args.add_argument('--proof',type=Path,help='reuse source-matched research facets from this exact compiler invocation');args.add_argument('--bindings-only',action='store_true',help='check sources, compiler bindings and kernels');args=args.parse_args()
base=args.lower.resolve();sdk=args.sdk.resolve();here=Path(__file__).resolve().parent;root=Path(sp.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip());parent=here.parent
pin='c5b5a9143c1ee13596fdb48b09936602520f6df8';resident='5b67e4d07d39af5605722970b262dd09a23073f3'
respath=parent.parent.relative_to(root)/'reissue/resident'
fetch=lambda locator:sp.check_output(['git','-C',root,'show',str(locator)])
sha=lambda data:hashlib.sha256(data).hexdigest()
records=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
sources=json.loads((parent/'sources.json').read_text())
def ref(n):
    p=Path(n+'.lean')
    if (here/p).exists():return (here/p).read_bytes()
    if n=='BaseRead':return fetch(resident+':'+str(respath/p))
    if (parent/p).exists():return (parent/p).read_bytes()
    if n in sources:return fetch(sources[n])
    return (w/'joined'/p).read_bytes()
with tempfile.TemporaryDirectory(prefix='resident-source-cli-') as tmp:
    w=Path(tmp);u=w/'upper';p=w/'product';u.mkdir();p.mkdir()
    (w/'version').write_bytes(fetch(pin+':version'))
    kit=w/'sources.py';kit.write_bytes(fetch('2fdd9b709:research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-c326/sources.py'))
    sp.run([sys.executable,kit,root,w],check=True)
    env={**os.environ,'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(u)+':'+str(p)}
    done=set()
    def go(n):
        if n in done:return
        record=records[n];file=Path(*n.split('.'));source=file.with_suffix('.lean')
        for k in record['direct']:go(k)
        done.add(n);d=p if n.startswith(('Patchelf.','Cli.')) else u
        data=(base/source).read_bytes() if n.startswith('Cli.') else fetch(pin+':lean/'+str(source)) if n.startswith('Patchelf.') else ref(n)
        assert sha(data)==record['source'],n
        (d/file).parent.mkdir(parents=True,exist_ok=True);(d/source).write_bytes(data)
        candidate=base if d==p else args.proof
        matches=candidate is not None and all((candidate/file.with_suffix(ext)).is_file() and sha((candidate/file.with_suffix(ext)).read_bytes())==h for ext,h in record['facets'].items())
        if matches:
            for ext in record['facets']:shutil.copyfile(candidate/file.with_suffix(ext),d/file.with_suffix(ext))
        else:sp.run([sdk/'lean','-DwarningAsError=true','-o',file.with_suffix('.olean'),source],cwd=d,env=env,check=True)
        for ext,h in record['facets'].items():assert sha((d/file.with_suffix(ext)).read_bytes())==h,(n,ext)
    for n in ['Patchelf.Main','UsefulAdd','ReissuePublic']:go(n)
    sp.run([sys.executable,parent.parent/'original/roster.py',sdk,w/'observed.gz','Patchelf.Main','UsefulAdd','ReissuePublic'],cwd=w,env=env,check=True)
    assert json.loads(gzip.decompress((w/'observed.gz').read_bytes()))==records
    for n in ['Patchelf.Elf.OrderedAdd','Registration','UsefulAdd','ReissuePublic']:sp.run([sdk/'leanchecker',n],env=env,cwd=u,check=True)
    if args.bindings_only:
        print("Verified all Git inputs, actual direct bindings, artifacts and four selected kernel roots");sys.exit(0)
    (w/'one').mkdir();(w/'out').mkdir();(w/'data').mkdir()
    historical=parent/'on-b192';originals=json.loads(gzip.decompress((historical/'commands.json.gz').read_bytes()))
    with tarfile.open(historical/'files.tar.gz') as t:
        for n,case in originals.items():(w/'one'/n).write_bytes(t.extractfile(case['original']['sha256']).read())
    env.update(BATCH_ADD_INPUTS=str(w/'one'),BATCH_ADD_OUTPUTS=str(w/'out'))
    def check(cmd,expected):
        actual=sp.check_output(cmd,env=env,cwd=w,stderr=sp.STDOUT);assert actual==expected,(str(cmd[1]),actual)
    check([sdk/'lean',parent/'DataGrid.lean'],(parent/'grid.log').read_bytes())
    assert all(sha((w/'out'/(n+'-'+k)).read_bytes())==z['sha256'] for n,c in originals.items() for k,z in c['publications'].items())
    check([sdk/'lean','--run',parent/'SourceCases.lean',w/'one',w/'out'],(parent/'source.log').read_bytes())
    with tarfile.open(here/'source-cases.tar.gz') as t:
        for f in t:
            assert len(Path(f.name).parts)==1 and f.isfile()
            (w/'data'/f.name).write_bytes(t.extractfile(f).read())
    for tool in ['More','QualifiedSeries','Controls']:(w/(tool+'.lean')).write_bytes(fetch(resident+':'+str(respath/(tool+'.lean'))))
    for tool,log in [('More','series'),('QualifiedSeries','qualified'),('Controls','controls')]:
        check([sdk/'lean',w/(tool+'.lean')],(here/(log+'.log')).read_bytes())
    manifest=json.loads(gzip.decompress((here/'files.json.gz').read_bytes()))
    assert all(sha((w/'data'/n).read_bytes())==h for n,h in manifest['sources'].items())
    assert all(sha((w/'series'/n).read_bytes())==h for n,h in manifest['series'].items())
    print('Verified both source certificates, historical registered winners, 25 single-call publications, 24 restarted publications and seven folded-source controls')
