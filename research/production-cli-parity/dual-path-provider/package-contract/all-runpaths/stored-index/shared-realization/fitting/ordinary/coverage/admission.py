"""Run the two original-source selectors in a shared, verified FitSourceIngress environment."""
import gzip,hashlib,json,os,subprocess as sp,sys,tempfile
from pathlib import Path
p=Path(__file__).resolve().parent
ledger=p.parent/'eligibility'
records=json.loads(gzip.decompress((ledger/'product-bindings.json.gz').read_bytes()))
records.update(json.loads((ledger/'receipt.json').read_bytes())['upper'])
search=[Path(x) for x in os.environ['LEAN_PATH'].split(os.pathsep)]
seen=set()
def verify(name):
    if name in seen:return
    r=records[name];rel=Path(*name.split('.'))
    base=next(path/rel for path in search if (path/rel).with_suffix('.olean').is_file())
    for ext,expected in {'.lean':r['source'],**r['facets']}.items():
        assert hashlib.sha256(base.with_suffix(ext).read_bytes()).hexdigest()==expected,(name,ext)
    for dep,h in r['direct'].items():
        assert records[dep]['facets']['.olean']==h
        verify(dep)
    seen.add(name)
verify('FitSourceIngress')
assert len(seen)==149
files=json.loads((p/'results.json').read_bytes())['files']
with tempfile.TemporaryDirectory() as tmp:
    cmd=[Path(sys.argv[1]).resolve()/'lean','--run',p/'Admission.lean',tmp,*(f['path'] for f in files)]
    proc=sp.run(cmd,check=True,capture_output=True,text=True)
    lines=proc.stdout.strip().splitlines()
    assert len(lines)==len(files)
    result=[]
    for i,(f,line) in enumerate(zip(files,lines)):
        n,canonical,ingress=line.split('\t');assert int(n)==i
        assert hashlib.sha256(Path(f['path']).read_bytes()).hexdigest()==f['sha']
        v={'file_sha256':f['sha'],'canonical':canonical,'ingress':ingress}
        if ingress=='eligible':
            v['candidate_sha256']=hashlib.sha256((Path(tmp)/str(i)).read_bytes()).hexdigest()
            v['native_bytes']=v['candidate_sha256']==f['commands']['027b'].get('sha')
        result.append(v)
print(json.dumps(result,indent=1))
