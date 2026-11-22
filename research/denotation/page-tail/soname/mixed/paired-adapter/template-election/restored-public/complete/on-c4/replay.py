"""Verify the c4 package union and exercise its source-qualified and excluded files."""
import argparse
import concurrent.futures
from contextlib import ExitStack
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

HERE=Path(__file__).resolve().parent
REPO=next(p for p in HERE.parents if (p/'.git').exists())
ALLOC=REPO/'research/denotation/shared-index-choice/licensed-add'
NIX=REPO/'research/production-cli-parity/add-rpath-composition/role-transfer/common-index/public/named-site/record-backed-roles/split-stop/shared-rows/normal-native-fabc99469/retained-bootstrap/storage-policy/prefix-publication'
FIXTURES=REPO/'research/production-cli-parity/add-rpath-composition/role-transfer/common-index/public/named-site/normal-native-8d616f014/three-fixtures.tar.gz'
def load(p):return json.loads(gzip.decompress(p.read_bytes()))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def path(m):return Path(*m.split('.')).with_suffix('.lean')
def graph():
    old=load(HERE.parent.parent/'bindings.json.gz')['graph']|load(HERE.parent/'surviving.json.gz')['added']
    delta=load(HERE/'bindings.json.gz')
    return {m:r for m,r in old.items() if m not in delta['omit']}|delta['override'],old
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sdk',type=Path)
    parser.add_argument('product',type=Path,help='source-complete c4 ordinary VM prefix')
    parser.add_argument('--proof',type=Path,help='reuse authenticated, already compiled c4 research modules')
    parser.add_argument('--a2d',type=Path,help='add the source-bound a2d8 Main + PrefixPublication comparison')
    parser.add_argument('--nix',type=Path,help='installed Nix loader SHA 564e8721…')
    args=parser.parse_args()
    sdk=args.sdk.resolve()
    product=args.product.resolve()
    g,old=graph()
    with tempfile.TemporaryDirectory(prefix='patchelf-c4-five-') as tmp,ExitStack() as stack:
        temp=Path(tmp);upper=temp/'proof';upper.mkdir()
        warm=None if args.proof is None else args.proof.resolve()
        sources=[stack.enter_context(tarfile.open(f)) for f in [HERE.parent.parent/'proof-sources.tar.gz',HERE.parent/'proof-sources.tar.gz',HERE/'proof-delta.tar.gz']]
        def run(cmd,search=None,cwd=temp):
            env=os.environ|{'LEAN_PATH':os.pathsep.join(map(str,search or [upper,product])),'PATH':str(sdk)+':'+os.environ['PATH']}
            for k in ['LD_PRELOAD','LD_AUDIT','LD_LIBRARY_PATH','PATCHELF_DEBUG']:env.pop(k,None)
            return subprocess.run(cmd,cwd=cwd,env=env,check=True,capture_output=True,text=True).stdout.strip()
        def verify(folder,m,r):
            f=folder/path(m)
            assert sha(f)==r['source'],m
            for ext,h in r['facets'].items():assert sha(f.with_suffix(ext))==h,(m,ext)
        done=set()
        for m,r in g.items():
            if m.startswith(('Cli.','Patchelf.')):
                verify(product,m,r);done.add(m);continue
            p=upper/path(m)
            p.write_bytes(next(t.extractfile(p.name).read() for t in reversed(sources) if p.name in t.getnames()))
            assert sha(p)==r['source'],m
            if warm and m!='PackageJoin':
                verify(warm,m,r)
                for ext in r['facets']:os.link((warm/path(m)).with_suffix(ext).resolve(),p.with_suffix(ext))
                done.add(m)
        def build(m):
            p=path(m);run([sdk/'lean','-DwarningAsError=true','-o',p.with_suffix('.olean'),p],cwd=upper)
            verify(upper,m,g[m]);return m
        def edges(m):
            base=product if m.startswith(('Patchelf.','Cli.')) else upper
            deps=run([sdk/'lean','--deps',base/path(m)],cwd=base).splitlines()
            found={'.'.join(Path(x).relative_to(t).with_suffix('').parts) for x in deps for t in [upper,product] if Path(x).is_relative_to(t)}
            assert sorted(found)==g[m]['direct'],m
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            while len(done)<len(g):
                ready=sorted(m for m,r in g.items() if m not in done and set(r['direct'])<=done)
                assert ready
                done.update(pool.map(build,ready))
            list(pool.map(edges,g))
        run([sdk/'leanchecker','--fresh','PackageJoin'])
        assert run([sdk/'lean','-DwarningAsError=true',HERE/'Audit.lean'])==(HERE/'axioms.txt').read_text().strip()
        def exercise(driver,*argv,search=None):return run([sdk/'lean','--run',driver,*argv],search)
        cli=temp/'Run.lean';cli.write_text('import Patchelf.Main\n')
        with tarfile.open(HERE/'sources.tar.gz') as t:
            for n in t.getnames():(temp/n).write_bytes(t.extractfile(n).read())
        with tarfile.open(FIXTURES) as t:(temp/'libpkgdep.so').write_bytes(t.extractfile('libpkgdep.so').read())
        observed=json.loads((HERE/'terminals.json').read_text())
        cases=(HERE/'objects.txt').read_text().strip()
        assert exercise(ALLOC/'watch-publication/Package.lean',temp/'dest',*[temp/s.split()[0] for s in cases.splitlines()])==cases
        if args.a2d:
            prior=args.a2d.resolve();seen=set()
            def check_old(m):
                if m in seen:return
                seen.add(m);verify(prior,m,old[m])
                for i in old[m]['direct']:check_old(i)
            check_old('PrefixPublication');check_old('Patchelf.Main')
        for name,row in observed.items():
            p=temp/name
            assert sha(p)==row['source']
            for old_mode,key in [(False,'c4'),(True,'a2d8')]:
                if old_mode and not args.a2d:continue
                search=[prior] if old_mode else [upper,product]
                out=temp/(name+key);certificate=temp/(name+key+'-cert')
                exercise(cli,'--add-rpath','x','--output',out,p,search=search)
                assert sha(out)==row[key]['output']
                ctx=exercise(ALLOC/'uniform-dispatch/PrefixCase.lean',p,certificate,search=search)
                assert ctx==row[key]['qualifier'] and (not certificate.exists() if not old_mode else sha(certificate)==sha(out))
                assert exercise(HERE/'Retained.lean',p,out)==row[key]['roots']
                live=run(['python3','-IS','-c','import ctypes,sys;d=ctypes.CDLL(sys.argv[1]);b=ctypes.c_ubyte.in_dll(d,"watch");print(d.value(),b.value,ctypes.c_uint16.from_address(ctypes.addressof(b)).value)',out])
                assert live==row[key]['live']
        if args.nix:
            source=args.nix.resolve();assert sha(source).startswith('564e8721')
            for i,(arg,mode) in enumerate([('$ORIGIN/../lib','first'),('$ORIGIN/plugins','repeat')]):
                out=temp/f'nix-{i}';exercise(cli,'--add-rpath',arg,'--output',out,source)
                assert exercise(NIX/'PublicationCase.lean',source,arg,mode,out)==(HERE/'nix.txt').read_text().splitlines()[i]
                source=out
        print(json.loads((HERE/'cost.json').read_text())['closures']['five'])
if __name__=='__main__':main()
