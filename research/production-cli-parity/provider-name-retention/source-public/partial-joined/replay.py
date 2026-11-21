"""Rebuild the qualified ecbf ordinary provider consumer from Git or exact verified inputs."""
import argparse
import concurrent.futures
import graphlib
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
DIGEST = lambda data: hashlib.sha256(data).hexdigest()
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ir')
def run(args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)
def main():
    ap = argparse.ArgumentParser(__doc__)
    for key in ['git','cli','sdk']:
        ap.add_argument('--'+key, required=True, type=Path)
    ap.add_argument('--donor', type=Path, action='append', default=[])
    ap.add_argument('--sources-only', action='store_true')
    ap.add_argument('--jobs', type=int, default=2)
    a = ap.parse_args()
    routes = json.load(gzip.open(HERE/'routes.json.gz'))
    ledger = json.load(gzip.open(HERE/'bindings.json.gz'))
    def git(revpath):
        return subprocess.check_output(['git','-C',a.git,'show',revpath])
    archive = tarfile.open(fileobj=io.BytesIO(git(':'.join(routes['archive']))))
    def payload(route,f):
        kind,*v = route
        if kind=='product': return git(routes['product']+':lean/'+str(f))
        if kind=='cli': return (a.cli/f).read_bytes()
        if kind=='git': return git(':'.join(v))
        if kind=='archive': return archive.extractfile(v[0]).read()
        if kind=='file': return (HERE/'source'/v[0]).read_bytes()
        raise ValueError(kind)
    with tempfile.TemporaryDirectory(prefix='ordinary-arms-') as scratch:
        base=Path(scratch); w=base/'lean'; w.mkdir()
        (base/'version').write_bytes(git(routes['product']+':version'))
        def f(k):return Path(*k.split('.')).with_suffix('.lean')
        for k,row in ledger.items():
            source=f(k); dest=w/source; dest.parent.mkdir(parents=True,exist_ok=True)
            route=routes['routes'][k]
            if route[0]=='patch':
                dest.write_bytes(payload(route[1],source))
                run(['patch','--silent','-p1','-i',HERE/'source'/route[2]],cwd=w)
            else: dest.write_bytes(payload(route,source))
            assert DIGEST(dest.read_bytes())==row['source'], k
        print('verified source count',len(ledger),flush=True)
        if a.sources_only:return
        sdk=a.sdk.resolve(); env=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
        def build(k):
            src=f(k); row=ledger[k]; digests=row['facets']; chosen=None
            for donor in a.donor:
                donor=donor.resolve()
                if all((donor/src.with_suffix(s)).is_file() and
                       DIGEST((donor/src.with_suffix(s)).read_bytes())==d for s,d in digests.items()):
                    chosen=donor
                    break
            if chosen:
                for suffix in digests:
                    p=src.with_suffix(suffix); shutil.copyfile(chosen/p,w/p)
            else:
                run([sdk/'lean','-DwarningAsError=true','-o',src.with_suffix('.olean'),src],cwd=w,env=env)
            for ext,digest in digests.items():assert DIGEST((w/src.with_suffix(ext)).read_bytes())==digest,(k,ext)
            deps=subprocess.check_output([sdk/'lean','--deps',src],cwd=w,env=env,text=True).splitlines()
            actual={'.'.join(Path(x).relative_to(w).with_suffix('').parts) for x in deps if Path(x).is_relative_to(w)}
            assert actual==set(row['deps']),k
            assert all(ledger[n]['artifact']==row['deps'][n] for n in actual),k
        order=graphlib.TopologicalSorter({k:list(row['deps']) for k,row in ledger.items()});order.prepare()
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
            pending={}
            while order.is_active():
                for k in order.get_ready():pending[pool.submit(build,k)]=k
                done,_=concurrent.futures.wait(pending,return_when=concurrent.futures.FIRST_COMPLETED)
                for j in done:j.result();order.done(pending.pop(j))
        for module in ['ChangedProvider','GroupPublication','StandaloneProvider']:
            run([sdk/'leanchecker',module],cwd=w,env=env)
        import sys
        with tarfile.open(fileobj=io.BytesIO(git('6b28846048289650190e9687cf5dd21d389a93d5:research/production-cli-parity/provider-name-retention/fixtures.tar.gz'))) as z:
            fixtures=base/'cases';fixtures.mkdir();z.extractall(fixtures,filter='data')
        grid=base/'grid.py';grid.write_bytes(git('6b28846048289650190e9687cf5dd21d389a93d5:research/production-cli-parity/provider-name-retention/grid.py'))
        run([sys.executable,grid],cwd=base)
        makecase=base/'makecase.py';makecase.write_bytes(git('6b28846048289650190e9687cf5dd21d389a93d5:research/production-cli-parity/provider-name-retention/makecase.py'))
        run([sys.executable,'-c','from pathlib import Path; import makecase; makecase.extra(Path.cwd())'],cwd=base)
        generator=base/'generate.py'
        generator.write_bytes(git('cf02e9f07a9f352b00203a26baeb2dcd54a51428:research/production-cli-parity/provider-name-retention/original-group/generate.py'))
        run([sys.executable,'-c','from pathlib import Path;import sys,generate; generate.generate(sys.argv[1],Path("cases"))',a.git.resolve()],cwd=base)
        outputs=base/'certificates';outputs.mkdir()
        rows=run([sdk/'lean',HERE/'CertCases.lean'],cwd=w,env={**env,'PROVIDER_CASES':str(fixtures),'PROVIDER_OUTPUTS':str(outputs)},capture_output=True,text=True)
        print(rows.stdout)
        assert rows.stdout==(HERE/'cases.log').read_text()
        actual={x.name:DIGEST(x.read_bytes()) for x in outputs.iterdir()}
        assert actual==json.loads((HERE/'outputs.json').read_text())
        print('verified direct import count',sum(len(r['deps']) for r in ledger.values()))
if __name__=='__main__':main()
