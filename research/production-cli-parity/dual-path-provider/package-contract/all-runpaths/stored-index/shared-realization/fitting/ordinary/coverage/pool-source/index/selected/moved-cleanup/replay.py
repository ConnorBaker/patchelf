"""Source, import, facet, kernel and command checks for reached moved cleanup."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
parent = here.parent
repos = runpy.run_path(str(parent/'replay.py'))
sha = repos['sha']
repo = repos['repo']
version = '74a206848bb27d4897bb98225b56bb5916509916'
cli = '7802da01beb530bf051ab657443f9cd9bc3e1a29'

def check(a):
    sdk, fixture = a.sdk.resolve(), a.source.resolve()
    packet = here/'pointwise' if a.pointwise else here
    manifest = json.loads(gzip.decompress((packet/'bindings.json.gz').read_bytes()))
    expected = json.loads((packet/'cases.json').read_text())
    assert sha(fixture)==expected['installed']['source']
    with tempfile.TemporaryDirectory(prefix='moved-cleanup-') as tmp:
        work = Path(tmp)
        upper = work/'upper'
        upper.mkdir()
        lower = a.lower.resolve() if a.lower else work/'lower'
        if not a.lower:
            lower.mkdir()
            (work/'version').write_bytes(subprocess.check_output(['git','show',version+':version'],cwd=repo))
        env = os.environ|dict(LEAN_PATH=os.pathsep.join(map(str,[upper,lower])),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
        def cmd(*args,cwd=upper):
            return subprocess.check_output(args,cwd=cwd,env=env,text=True)
        assert '4.29.1' in cmd(sdk/'lean','--version')
        order = []
        def visit(n):
            if n in order: return
            for d in manifest[n]['direct']: visit(d)
            order.append(n)
        visit('CheckMoved')
        assert set(order)==set(manifest)
        def src(n): return Path(*n.split('.')).with_suffix('.lean')
        def is_product(n):return n.startswith(('Patchelf.','Cli.'))
        def verify(n,tree,build):
            rec=manifest[n]
            rel=src(n); f=tree/rel
            assert sha(f)==rec['sourceSHA'],n
            if build: cmd(sdk/'lean','-DwarningAsError=true','-o',rel.with_suffix('.olean'),rel,cwd=tree)
            paths=cmd(sdk/'lean','--deps',rel,cwd=tree).splitlines()
            deps=[]
            for v in map(Path,paths):
                if v.is_relative_to(sdk.parent):continue
                owner=next(t for t in (upper,lower) if v.is_relative_to(t))
                deps.append(str(v.relative_to(owner).with_suffix('')).replace('/','.'))
            assert sorted(deps)==sorted(rec['direct']),(n,deps)
            for e,h in rec['facets'].items():
                facet=f.with_suffix(e)
                assert facet.is_file(),(n,e)
                if a.lower: assert sha(facet)==h,(n,e)
        for n in filter(is_product,order):
            rel=src(n); f=lower/rel
            gitdir=(a.cli or repo/'lean/.lake/packages/Cli') if n.startswith('Cli.') else repo
            ref=cli+':'+str(rel) if n.startswith('Cli.') else version+':lean/'+str(rel)
            b=subprocess.check_output(['git','show',ref],cwd=gitdir)
            if not a.lower:
                f.parent.mkdir(parents=True,exist_ok=True)
                f.write_bytes(b)
            assert f.read_bytes()==b,n
            verify(n,lower,not a.lower)
        repos['sources'](upper,lower)
        runpy.run_path(str(parent/'moved-objects/check.py'))['materialize'](repo,parent/'moved-objects',upper)
        for module in ['VCore','VersionForecast']:
            shutil.copyfile(parent/'moved-versions'/(module+'.lean'),upper/(module+'.lean'))
        for p in here.glob('*.lean'): shutil.copyfile(p,upper/p.name)
        if a.pointwise:
            for p in packet.glob('*.lean'):shutil.copyfile(p,upper/p.name)
            cmd('patch','--batch','-p0','-i',packet/'changes.patch')
        for n in filter(lambda n:not is_product(n),order):verify(n,upper,True)
        for n in ('MovedCleanup','MovedSites'):cmd(sdk/'leanchecker',n)
        print('verified',len(order),'modules and both roots',flush=True)
        if a.retention_report:
            report = a.retention_report.resolve()
            subprocess.run([sys.executable, parent/'clean-retention/replay.py', sdk,
                            upper, lower, fixture, report], check=True, cwd=work, env=env)
        editor = None
        if a.editor:
            editor = a.editor.resolve()
            if editor.suffix=='.zst':
                dest=work/'editor'
                with dest.open('wb') as stream:subprocess.run(['zstd','-dqc',editor],stdout=stream,check=True)
                dest.chmod(0o755);editor=dest
            assert sha(editor)=='5a55eeee92ded6f165c7e4ee74a17791fd50ed72b5aa29359b654f2f306a5342'
        if a.timing:
            print(cmd(sdk/'lean','-DwarningAsError=true','--run','Bench.lean',fixture),end='',flush=True)
        original=fixture.read_bytes()
        soname=runpy.run_path(str(here/'controls.py'))['soname']
        for case in a.case or expected:
            rec=expected[case]
            f=work/case
            if case=='installed': f=fixture
            elif case in ('object','interior'):
                cmd(sys.executable,parent/'moved-objects/object-suffix.py',fixture,f)
                if case=='interior':
                    import struct
                    b=bytearray(f.read_bytes())
                    shoff,=struct.unpack_from('<Q',b,40)
                    stride,=struct.unpack_from('<H',b,58)
                    sym=struct.unpack_from('<IIQQQQIIQQ',b,shoff+24*stride)
                    sizeOfObject=sym[4]+4*sym[9]+16
                    assert struct.unpack_from('<Q',b,sizeOfObject)==(5,)
                    struct.pack_into('<Q',b,sizeOfObject,1);f.write_bytes(b)
            elif case in ('suffix','adjacent'): f.write_bytes(soname(original,case=='suffix'))
            elif case=='marker':
                assert original.count(b'$ORIGIN/\0')==1
                f.write_bytes(original.replace(b'$ORIGIN/\0',b'XXXXXXXX\0'))
            elif case=='versionAlias':
                import struct
                b=bytearray(original);assert struct.unpack_from('<I',b,45664)==(14763,)
                struct.pack_into('<I',b,45664,14775);f.write_bytes(b)
            else:raise ValueError(case)
            assert sha(f)==rec['source']
            raw,clean=work/'raw',work/'clean'
            log=cmd(sdk/'lean','-DwarningAsError=true','--run','CheckMoved.lean',f,raw,clean)
            assert log==rec['output'] and sha(raw)==rec['raw'] and sha(clean)==rec['clean'],case
            if editor:
                dest=work/'native.out'
                cmd(editor,'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',dest,f)
                assert dest.read_bytes()==clean.read_bytes(),case
            assert sha(f)==rec['source']
            print(case,rec['clean'],flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sdk',type=Path,help='Lean 4.29.1 SDK bin directory')
    parser.add_argument('source',type=Path,help='original Conda libzstd.so.1.5.7')
    parser.add_argument('--lower',type=Path,help='exact flat 74 product source/facet tier; verifies all recorded facet hashes. Omit for a new source-bound compile with fresh local artifacts.')
    parser.add_argument('--cli',type=Path,help='Lean CLI Git checkout containing 7802da01')
    parser.add_argument('--editor',type=Path,help='optional verified 74 executable or .zst archive for actual normal FORCE comparison')
    parser.add_argument('--retention-report',type=Path,help='also verify post-cleanup retention using this same compiled prefix and write its report to DIR')
    parser.add_argument('--pointwise',action='store_true',help='run the pointwise successor and its seven controls')
    parser.add_argument('--case',action='append',choices=['installed','adjacent','suffix','object','versionAlias','marker','interior'])
    parser.add_argument('--timing',action='store_true',help='measure the pointwise and contiguous implementations over the same installed-file resources')
    args=parser.parse_args()
    if args.timing and not args.pointwise:parser.error('--timing requires --pointwise')
    if args.case and 'interior' in args.case and not args.pointwise:parser.error('--case interior requires --pointwise')
    if args.pointwise and args.retention_report:parser.error("the downstream retention ledger is bound to the previous source result")
    check(args)
