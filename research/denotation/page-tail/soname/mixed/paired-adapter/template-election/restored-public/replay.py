"""Build both union roots and exercise the original-qualified published results on a2d8."""
from pathlib import Path
from contextlib import ExitStack
import argparse, concurrent.futures, gzip, hashlib, json, os, shutil, struct, subprocess, sys, tarfile, tempfile
HERE=Path(__file__).resolve().parent
REPO=next(p for p in HERE.parents if (p/'.git').exists())
ARCHIVE=REPO/'research/production-cli-parity/add-rpath-composition/role-transfer/common-index/public/named-site/normal-native-8d616f014/three-fixtures.tar.gz'
def execute(sdk,flat,tmp,profile=None):
    ledger=json.load(gzip.open(HERE/'bindings.json.gz'));g=ledger['graph'];revision=ledger['product']
    extra=HERE/'complete'
    if profile:
        addition=json.loads(gzip.decompress((extra/(profile+'.json.gz')).read_bytes()))
        assert addition['product']==revision
        assert hashlib.sha256((HERE/'bindings.json.gz').read_bytes()).hexdigest()==addition['base_sha256']
        assert not (g.keys() & addition['added'].keys())
        g.update(addition['added'])
        ledger['cost']=addition['cost']
    base=tmp/'product';base.mkdir();src=tmp/'proof';src.mkdir()
    env=os.environ|{'LEAN_PATH':str(src)+os.pathsep+str(base),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
    for k in ['LD_PRELOAD','LD_LIBRARY_PATH','LD_AUDIT','PATCHELF_DEBUG']:env.pop(k,None)
    def run(args,cwd=src):return subprocess.run(args,cwd=cwd,env=env,check=True,capture_output=True,text=True)
    def sha(data):return hashlib.sha256(data).hexdigest()
    def rel(m,ext):return Path(*m.split('.')).with_suffix(ext)
    def verify(f,record):
        assert sha(f.read_bytes())==record['source'],f
        for ext,h in record['facets'].items():assert sha(f.with_suffix(ext).read_bytes())==h,(f,ext)
    normal=set()
    def close(root):
        if root not in normal:
            normal.add(root)
            for m in g[root]['direct']:close(m)
    close('Patchelf.Main')
    for m in normal:
        r=g[m];f=flat/rel(m,'.lean');verify(f,r)
        for ext in ['.lean',*r['facets']]:
            dst=base/rel(m,ext);dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(f.with_suffix(ext),dst)
    with ExitStack() as stack:
        archives=[stack.enter_context(tarfile.open(HERE/'proof-sources.tar.gz'))]
        if profile:
            archives.append(stack.enter_context(tarfile.open(extra/'proof-sources.tar.gz')))
        def proof(name):
            if profile=='all-sections' and name=='DeclaredPrefix.lean':
                return (extra/'all-DeclaredPrefix.lean').read_bytes()
            owner,=[t for t in archives if name in t.getnames()]
            return owner.extractfile(name).read()
        for m,r in g.items():
            if m in normal:continue
            prod=m.startswith('Patchelf.')
            p=(base if prod else src)/rel(m,'.lean');p.parent.mkdir(parents=True,exist_ok=True)
            b=(subprocess.check_output(['git','show',revision+':lean/'+rel(m,'.lean').as_posix()],cwd=REPO)
               if prod else proof(p.name))
            assert sha(b)==r['source'];p.write_bytes(b)
    # Authenticate every project edge as actually resolved by Lean, including metaprogram imports.
    def deps(f,cwd):
        paths=run([sdk/'lean','--deps',f],cwd).stdout.splitlines()
        return sorted({'.'.join(Path(x).relative_to(t).with_suffix('').parts) for x in paths for t in [src,base] if Path(x).is_relative_to(t)})
    done=set(normal)
    def build(m):
        p=base if m.startswith('Patchelf.') else src;f=p/rel(m,'.lean')
        run([sdk/'lean','-DwarningAsError=true','-o',rel(m,'.olean'),rel(m,'.lean')],p)
        verify(f,g[m]);return m
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        while len(done)<len(g):
            batch=sorted(m for m,r in g.items() if m not in done and set(r['direct'])<=done)
            assert batch,'cyclic or missing source'
            done.update(pool.map(build,batch))
        def check(m):
            folder=base if m.startswith(('Patchelf.','Cli.')) else src
            assert deps(folder/rel(m,'.lean'),folder)==g[m]['direct'],m
        list(pool.map(check,sorted(done)))
    roots=['CompletePackage','CompleteComparison'] if profile else ['PackageUnion','ComparisonUnion']
    for m in roots:run([sdk/'leanchecker','--fresh',m])
    audit=extra if profile else HERE
    assert run([sdk/'lean','-DwarningAsError=true',audit/'Audit.lean']).stdout.strip()==(audit/'axioms.txt').read_text().strip()
    control=tmp/'sources';control.mkdir()
    with tarfile.open(ARCHIVE) as t:
        for n in ['source','libpkgdep.so']:(control/n).write_bytes(t.extractfile(n).read())
    old=bytearray((control/'source').read_bytes());assert struct.unpack_from('<Q',old,24)==(0,)
    struct.pack_into('<Q',old,24,672);(control/'entry672').write_bytes(old)
    filecase=REPO/'research/production-cli-parity/add-rpath-composition/role-transfer/common-index/public/named-site/file-result/FileCase.lean'
    run([sdk/'lean','--run',filecase,'source','entry672'],control)
    (control/'Run.lean').write_text('import Patchelf.Main\n')
    facts=json.loads((HERE/'entrypoint.json').read_text())['fixed']
    for n in ['source','entry672']:
        run([sdk/'lean','--run','Run.lean','--add-rpath','x','--output','out',n],control)
        emitted=(control/'out').read_bytes();assert emitted==(control/(n+'.offered')).read_bytes()
        assert sha(emitted)==facts[n]['emitted']
        assert run([sys.executable,'-IS','-c','import ctypes;print(ctypes.CDLL("./out").value())'],control).stdout=='37\n'
    print(ledger['cost'])
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('sdk',type=Path);p.add_argument('flat',type=Path)
    p.add_argument('--profile',choices=['all-sections','surviving'])
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='joined-package-proof-') as t:execute(a.sdk.resolve(),a.flat.resolve(),Path(t),a.profile)
