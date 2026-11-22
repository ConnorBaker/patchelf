"""Rebuild the complete proof and run a concrete installed-file control on Lean 4.29.1."""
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

sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
selected=here.parent
base=runpy.run_path(str(selected/'replay.py'))
repo=base['repo']
pin='74a206848bb27d4897bb98225b56bb5916509916'
cli='7802da01beb530bf051ab657443f9cd9bc3e1a29'
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def git(r,ref,path):
    return subprocess.check_output(['git','show',f'{ref}:{path}'],cwd=r)

def materialize(upper,lower,graph):
    sources=json.loads(gzip.decompress((selected/'clean-retention/bindings.json.gz').read_bytes()))
    base['sources'](upper,lower)
    runpy.run_path(str(selected/'moved-objects/check.py'))['materialize'](repo,selected/'moved-objects',upper)
    for p in [*map(lambda n:selected/'moved-versions'/(n+'.lean'),('VCore','VersionForecast')),
              *(selected/'moved-cleanup').glob('*.lean')]:
        shutil.copyfile(p,upper/p.name)
    for n,r in sources.items():
        if n in graph and r.get('source'):shutil.copyfile(repo/r['source'],upper/(n+'.lean'))
    rv=selected/'moved-versions/after-clean/retained'
    old='research/production-cli-parity/runtime-path-stop/version-symbol-association/relocation-bindings/ImportFrame.lean'
    (upper/'ImportFrame.lean').write_bytes(git(repo,'ad46347ea33c29b6b272838cc70b63b11110876a',old))
    subprocess.run(['patch','--quiet','ImportFrame.lean',rv/'ImportFrame.patch'],cwd=upper,check=True)
    # Select the recorded content if an adjacent experiment uses the same short module name.
    archive=json.loads(gzip.decompress((selected.parents[3]/'command/sources.json.gz').read_bytes()))
    for n in ('NativeHeaderFrame','DecodedFrame'):
        (upper/(n+'.lean')).write_text(archive[n]['text'])
    for n in graph:
        if n.startswith(('Cli.','Patchelf.')):continue
        dest=upper/(n+'.lean')
        if dest.exists() and sha(dest)==graph[n]['sourceSHA']:continue
        paths=[here/dest.name,rv/dest.name,selected/'clean-retention'/dest.name,
               selected.parents[2]/'pool-one-write/row-order'/dest.name]
        paths.extend(selected.glob('*/**/'+dest.name))
        src=next((p for p in paths if p.is_file() and sha(p)==graph[n]['sourceSHA']),None)
        assert src is not None,n
        shutil.copyfile(src,dest)

def verify(args):
    sdk=args.sdk.resolve()
    product=args.product.resolve() if args.product else None
    fixture=args.original.resolve()
    graph=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
    expected=json.loads((here/'results.json').read_text())
    assert sha(fixture)==expected['installed']['source']
    with tempfile.TemporaryDirectory(prefix='checked-move-74-') as tmp:
        d=Path(tmp); upper=d/'upper'; lower=d/'lower'; upper.mkdir();lower.mkdir()
        env=os.environ|dict(PATH=str(sdk)+os.pathsep+os.environ['PATH'],
                            LEAN_PATH=os.pathsep.join(map(str,(upper,lower))))
        def run(*cmd,cwd=upper):
            return subprocess.check_output(cmd,cwd=cwd,env=env,text=True)
        assert 'version 4.29.1' in run(sdk/'lean','--version')
        actual={}
        built=set()
        def productName(n):return n.startswith(('Cli.','Patchelf.'))
        for n,rec in graph.items():
            if not productName(n):continue
            rel=Path(*n.split('.')).with_suffix('.lean')
            file=lower/rel;file.parent.mkdir(parents=True,exist_ok=True)
            if n.startswith('Cli.'):
                root=args.cli or repo/'lean/.lake/packages/Cli'
                if product and not args.cli:
                    # Native manifest identifies the exact source beside the imported facet.
                    file.write_bytes((product/rel).read_bytes())
                else:file.write_bytes(git(root,cli,rel))
            else:file.write_bytes(git(repo,pin,Path('lean')/rel))
            assert sha(file)==rec['sourceSHA'],n
            if product and (product/rel.with_suffix('.olean')).is_file():
                for ext,digest in rec['facets'].items():
                    f=product/rel.with_suffix(ext)
                    assert sha(f)==digest,(n,ext)
                    (lower/rel.with_suffix(ext)).symlink_to(f)
                built.add(n)
        (d/'version').write_bytes(git(repo,pin,'version'))
        materialize(upper,lower,graph)
        def check(n):
            if n in actual:return
            rec=graph[n]
            for child in rec['direct']:check(child)
            owner=lower if productName(n) else upper
            rel=Path(*n.split('.')).with_suffix('.lean')
            src=owner/rel
            assert sha(src)==rec['sourceSHA'],n
            deps=[]
            for file in map(Path,run(sdk/'lean','--deps',rel,cwd=owner).splitlines()):
                if file.is_relative_to(sdk.parent):continue
                root=lower if file.is_relative_to(lower) else upper
                deps.append(file.relative_to(root).with_suffix('').as_posix().replace('/','.'))
                assert file.is_file(),file
            assert sorted(deps)==sorted(rec['direct']),(n,deps)
            if n not in built:
                run(sdk/'lean','-DwarningAsError=true','-o',rel.with_suffix('.olean'),rel,cwd=owner)
            actual[n]=sha(src)
        for n in graph:check(n)
        for n in expected['roots']:run(sdk/'leanchecker',n)
        shutil.copyfile(here/'Audit.lean',upper/'Audit.lean')
        assert run(sdk/'lean','-DwarningAsError=true','Audit.lean').strip()==expected['audit']
        if args.with_prefix:
            consumer=args.with_prefix.resolve()
            invocation=[sys.executable,consumer] if consumer.suffix=='.py' else [consumer]
            subprocess.run([*invocation,upper,lower],env=env,cwd=upper,check=True)
        if args.proofs_only:return
        case=args.case
        src=fixture
        if case=='fieldObject':
            src=d/'field-object'
            run(sys.executable,selected/'clean-retention/field-object.py',fixture,src)
        if case=='suffix':
            src=d/'suffix'
            src.write_bytes(runpy.run_path(str(selected/'moved-cleanup/controls.py'))['soname'](fixture.read_bytes(),True))
        rec=expected[case]
        assert sha(src)==rec['source']
        out=d/'output'
        if 'sourceRun' in rec:
            text=run(sdk/'lean','-DwarningAsError=true','--run','CheckOriginal.lean',src,out).strip()
            assert text==rec['sourceRun']
            if 'output' in rec:assert sha(out)==rec['output']
            else:assert not out.exists()
        if 'complete' in rec:
            text=run(sdk/'lean','-DwarningAsError=true','--run','CheckOriginal.lean','--complete',src,out).strip()
            assert text==rec['complete']
            if 'output' in rec:assert sha(out)==rec['output']
            else:assert not out.exists()
        if 'mutants' in rec:
            assert run(sdk/'lean','-DwarningAsError=true','--run','CheckOriginal.lean','--paths',src).strip()==rec['mutants']
        print(case,sha(src),rec.get('output','refused'))

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('sdk',type=Path);a.add_argument('original',type=Path)
    a.add_argument('--product',type=Path,help='optional source/facet-authenticated 74a product prefix')
    a.add_argument('--cli',type=Path,help='Cli source checkout for a cold product import build')
    a.add_argument('--case',choices=['installed','suffix','fieldObject'],default='installed')
    a.add_argument('--proofs-only',action='store_true')
    a.add_argument('--with-prefix',type=Path,help='run a local consumer with authenticated upper and lower path arguments before cleanup')
    verify(a.parse_args())
