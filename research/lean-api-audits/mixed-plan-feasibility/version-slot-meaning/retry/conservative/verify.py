"""Check exact old source, selected certificate premises, resolved compiler inputs and strict retry proofs."""
import argparse,concurrent.futures,gzip,hashlib,json,os,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for n in ['repo','imports','sdk']:p.add_argument('--'+n,type=Path,required=True)
p.add_argument('--save',type=Path);a=p.parse_args();base=Path(__file__).resolve().parent;lib=a.imports.resolve();sdk=a.sdk.resolve()
git=lambda x:subprocess.check_output(['git','-C',a.repo,'show',x])
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
old='5f201abfd227f1077efc1d0b3f995ef45c942b7d';new='eff95d1057fa99266baa5d9a98d58b524102d174';file='lean/Patchelf/Elf/MixedPathSpelling.lean'
oldText=git(old+':'+file).decode()
assert oldText[:oldText.index('def mixedPathPlan')]==git(new+':'+file).decode().split('def mixedPathPlan')[0]
hist=(base/'Historical.lean').read_text()
assert oldText[oldText.index('def mixedPathPlan'):oldText.rindex('end Patchelf.Elf.NeededReplacement')]==hist[hist.index('def mixedPathPlan'):hist.index('\nset_option maxRecDepth')]
q='research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/action/ordinary-path-set/mixed-publication/shipping/source-total/joint-source-4f/ordinary/CertifiedPlan.lean'
def signature(text):
    return ' '.join(text.split('theorem certifiedResult ',1)[1].split(':= by',1)[0].split())
assert signature(git('bf1bfd2bc:'+q).decode())==signature((base/'CertificateBridge.lean').read_text())
with tempfile.TemporaryDirectory(prefix='conservative-editor-')as temp:
    t=Path(temp);env=dict(os.environ,LEAN_PATH=str(t)+':'+str(lib),PATH=str(sdk)+':'+os.environ['PATH'])
    modules=['Historical','Retry','CertificateBridge']
    logs={}
    for k in modules:
        src=t/(k+'.lean');src.write_bytes((base/src.name).read_bytes());r=subprocess.run([sdk/'lean','-DwarningAsError=true','-o',k+'.olean',src.name],env=env,cwd=t,check=True,capture_output=True,text=True)
        assert 'sorryAx' not in r.stdout and not r.stderr
        subprocess.run([sdk/'leanchecker',k],env=env,cwd=t,check=True);logs[k]=r.stdout
    ledger={}
    def audit(k):
        root=t if k in modules else lib
        stem=root/Path(*k.split('.'));f=stem.with_suffix('.lean')
        if k.startswith('Patchelf.'):
            assert f.read_bytes()==git(new+':lean/'+str(Path(*k.split('.')).with_suffix('.lean')))
            if k!='Patchelf.Elf.MixedPathSpelling':
                assert f.read_bytes()==git(old+':lean/'+str(Path(*k.split('.')).with_suffix('.lean')))
        refs={}
        for z in subprocess.check_output([sdk/'lean','--deps',f],cwd=t,env=env,text=True).splitlines():
            n=Path(z)
            for pre in [t,lib]:
                if n.is_relative_to(pre):refs['.'.join(n.relative_to(pre).with_suffix('').parts)]=sha(n);break
        return dict(source=sha(f),facets={x:sha(stem.with_suffix(x)) for x in ['.olean','.ir','.olean.private','.olean.server']if stem.with_suffix(x).exists()},direct=refs,physical=len(f.read_text().splitlines()))
    pending=set(modules)
    while pending:
        with concurrent.futures.ThreadPoolExecutor(max_workers=4)as pool:ledger.update(zip(pending,pool.map(audit,pending)))
        pending={k for r in ledger.values()for k in r['direct']}-ledger.keys()
    assert all(ledger[k]['facets']['.olean']==h for r in ledger.values()for k,h in r['direct'].items())
    data=json.dumps(ledger,sort_keys=True).encode()
    if a.save:a.save.write_bytes(gzip.compress(data,mtime=0))
    else:assert json.loads(data)==json.load(gzip.open(base/'proof-bindings.json.gz'))
    print(len(ledger),sum(r['physical'] for r in ledger.values()),sum(len(r['direct'])for r in ledger.values()),'three kernels')
