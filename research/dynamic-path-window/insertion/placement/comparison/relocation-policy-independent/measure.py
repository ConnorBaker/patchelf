"""Verify all fresh project compilation inputs and enumerate actual --deps, including meta imports."""
from pathlib import Path
import argparse,concurrent.futures,gzip,hashlib,json,os,subprocess
parser=argparse.ArgumentParser()
for n in ('build','previous','baseline','frozen','lake','mathlib','out'):parser.add_argument('--'+n,type=Path,required=True)
a=parser.parse_args();load=lambda f:json.loads(f.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
sources=load(a.previous/'parent-sources.json');art=load(a.previous/'parent-artifacts.json')
def passes(stage):
    return sorted([r for f in stage.glob('*-*/record.json') if (r:=load(f))['status']=='pass'],key=lambda r:r['utc'])
def add(r):
    f=Path(r['snapshot']);sources[f.stem]=dict(source=str(f),sha256=r['source_sha256']);art[f.stem]=r['artifact_sha256']
for r in passes(a.previous):add(r)
assert len(sources)==398
for n in sources:
    assert sha(Path(sources[n]['source']))==sources[n]['sha256'] and sha(a.build/'imports'/(n+'.olean'))==art[n]
frozen=load(a.frozen/'manifest.json')['modules'];records={}
codec={'RelocationParts','TypedRows','TypedTable','TypedRuntimeRoles'}
earlier=[r for r in passes(a.baseline) if Path(r['snapshot']).stem in codec]
assert len(earlier)==4
for r in earlier+passes(a.build):
    f=Path(r['snapshot']);n=f.stem
    assert f.stem not in art and sha(f)==frozen[n]['sha256']==r['source_sha256']
    assert sha(a.build/'imports'/(n+'.olean'))==r['artifact_sha256']
    assert r['imports']==art and r['compile_warning_free'] and r['audit_exit']==0
    assert set(r['axioms'])<={'propext','Classical.choice','Quot.sound'}
    records[n]=r;add(r)
assert set(records)==set(frozen)
env={k:v for k,v in os.environ.items() if k in ('HOME','PATH','LANG','LC_ALL','TMPDIR')}
env['LEAN_PATH']=str((a.build/'imports').resolve())
lake=a.lake.resolve();sdk=lake.parent.parent
env['LEAN_PATH']=subprocess.check_output([lake,'env','printenv','LEAN_PATH'],cwd=a.mathlib,env=env,text=True).strip()
registered={str((a.build/'imports'/(n+'.olean')).resolve()):n for n in sources}
roots=['RelocationPublic','RelocationChoiceMain','RelocationNamesMain','RelocationCompareMain','SymbolRunpathMain']
catalogue={};todo=set(roots)
def direct(n):
    f=Path(sources[n]['source']);result=subprocess.run([lake.with_name('lean'),'--deps',f],env=env,cwd=a.mathlib,text=True,capture_output=True,check=True)
    lines=f.read_text().splitlines();project={};external=[]
    for l in result.stdout.splitlines():
        p=Path(l).resolve()
        if str(p) in registered:
            dep=registered[str(p)];project[dep]=art[dep]
        elif p.is_relative_to(a.mathlib) or p.is_relative_to(sdk):external.append(str(p.relative_to(a.mathlib) if p.is_relative_to(a.mathlib) else p.relative_to(sdk)))
        else: raise ValueError((n,str(p)))
    return n,dict(source_sha256=sources[n]['sha256'],artifact_sha256=art[n],deps=project,external=external,
                   physical=len(lines),nonblank=sum(bool(l.strip()) for l in lines))
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    while todo:
        rows=list(pool.map(direct,sorted(todo)));catalogue.update(rows)
        todo={n for _,r in rows for n in r['deps'] if n not in catalogue}
def cone(roots):
    seen=set();stack=list(roots)
    while stack:
        n=stack.pop()
        if n in seen: continue
        seen.add(n);stack.extend(catalogue[n]['deps'])
    return seen
groups=[['SymbolRunpathMain'],['RelocationChoiceMain'],['RelocationPublic'],['RelocationPublic','RelocationChoiceMain'],
        ['RelocationPublic','RelocationChoiceMain','SymbolRunpathMain'],roots]
cost={}
for group in groups:
    c=cone(group);cost['+'.join(group)]=dict(modules=len(c),physical=sum(catalogue[n]['physical'] for n in c),
                                  nonblank=sum(catalogue[n]['nonblank'] for n in c))
audit={}
for n,r in records.items():
    deps=cone([n])-{n}
    assert all(r['imports'][k]==art[k] for k in deps)
    audit[n]=dict(owned=r['owned_declarations'],available=len(r['imports']),transitive=len(deps),
                  source_sha256=r['source_sha256'],artifact_sha256=r['artifact_sha256'],axioms=r['axioms'])
(a.out/'cost.json').write_text(json.dumps(cost,indent=2)+'\n')
(a.out/'verification.json').write_text(json.dumps(dict(parent=398,fresh_on_policy=17,reused_exact_codecs=4,records=audit,totals={k:sum(r[k] for r in audit.values()) for k in ('owned','available','transitive')}),indent=2)+'\n')
(a.out/'compiler-dependencies.json.gz').write_bytes(gzip.compress(json.dumps(catalogue,sort_keys=True).encode(),mtime=0))
print(cost)
