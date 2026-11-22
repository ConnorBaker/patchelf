"""Verify and replay the sparse writer against the authenticated d111 product and unforced proof prefix."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, runpy, shutil, subprocess, tempfile

HERE=Path(__file__).resolve().parent
OWNER=HERE.parent
FACETS=('.olean','.olean.private','.olean.server','.ir')
NEW=['StorageLaw','DefaultStorage','StorageBacking','StagedStorage']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def replay(sdk,native,research):
    ledger=OWNER/'normal-native-d11194a45/main.json.gz'
    assert sha(ledger)=='0307a3266ef9e94ac516ce69ab67bb6525721728634605e07ed44b860d3078e8'
    normal=json.loads(gzip.decompress(ledger.read_bytes()))
    assert sha(sdk/'lean')==normal['sdk']['lean']
    with tempfile.TemporaryDirectory(prefix='declared-storage-sparse-') as work:
        root=Path(work); up=root/'up'; up.mkdir()
        dirs=[up,research,native]
        env=os.environ|{'LEAN_PATH':os.pathsep.join(map(str,dirs)),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
        def run(*cmd,cwd=up):
            return subprocess.check_output(cmd,env=env,cwd=cwd,text=True).strip()
        for n in [*NEW,'Case']:
            src=n+'.lean'
            shutil.copyfile((HERE if (HERE/src).is_file() else OWNER)/src,up/src)
            run(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',src)
        for n in NEW:run(sdk/'leanchecker',n)
        orig=(OWNER/'Audit.lean').read_text()
        (up/'AuditSparse.lean').write_text(orig.replace('import StorageBacking','import StagedStorage').replace(
            '`DefaultStorage,`StorageBacking]', '`DefaultStorage,`StorageBacking,`StagedStorage]'))
        audited=run(sdk/'lean','-DwarningAsError=true','AuditSparse.lean')
        graph={}
        def visit(n):
            if n in graph:return
            rel=Path(*n.split('.')).with_suffix('.lean')
            parent=next(d for d in dirs if (d/rel.with_suffix('.olean')).is_file())
            f=parent/rel
            deps=[]
            for raw in run(sdk/'lean','--deps',rel,cwd=parent).splitlines():
                target=Path(raw)
                project=next((d for d in dirs if target.is_relative_to(d)),None)
                if not project:
                    assert target.is_relative_to(sdk.parent/'lib/lean'),target
                    continue
                deps.append('.'.join(target.relative_to(project).with_suffix('').parts))
            h={x:sha(f.with_suffix(x)) for x in FACETS if f.with_suffix(x).is_file()}
            if n in normal['modules']:
                m=normal['modules'][n]
                assert (m['sourceSHA'],m['facets'],sorted(set(m['direct'])))==(sha(f),h,sorted(set(deps))),n
            graph[n]={'source':sha(f),'facets':h,'direct':deps,'physical':len(f.read_bytes().splitlines())}
            for c in deps:visit(c)
        visit('StagedStorage')
        def cost():return [len(graph),sum(v['physical'] for v in graph.values()),sum(len(v['direct']) for v in graph.values())]
        proof=cost();visit('Case');fixture=cost()
        cases=root/'cases';cases.mkdir()
        runpy.run_path(str(OWNER/'cases.py'))['make'](cases)
        notes={}
        for name in ('width1','width8','width39','width40','width41','width96','first','two','width120','width121','peer-null','peer-null-mark'):
            f=cases/name;raw=cases/(name+'.raw');out=cases/(name+'.placed')
            result=run(sdk/'lean','-DwarningAsError=true','--run','Case.lean',f,raw,out)
            row={'source':sha(f),'observed':result}
            if raw.exists():row|={'raw':sha(raw),'placed':sha(out)}
            notes[name]=row
        return {'native':sha(ledger),'audit':audited,'kernelRoots':NEW,'moduleBindings':graph,'proofCost':proof,
                'fixtureCost':fixture,'cases':notes}
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    for n in ['sdk','native','research']:a.add_argument('--'+n,required=True,type=Path)
    a.add_argument('--save',action='store_true');p=a.parse_args()
    data=replay(p.sdk.resolve(),p.native.resolve(),p.research.resolve())
    f=HERE/'bindings.json.gz'
    if p.save:f.write_bytes(gzip.compress(json.dumps(data,sort_keys=True,separators=(',',':')).encode(),mtime=0))
    else:assert data==json.loads(gzip.decompress(f.read_bytes()))
    print(data['proofCost'],data['fixtureCost'],data['audit'])
