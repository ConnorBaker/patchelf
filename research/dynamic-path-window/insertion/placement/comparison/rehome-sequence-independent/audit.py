"""Recheck every project input to the nine new modules against the two established parents."""
from pathlib import Path
from functools import cache
import argparse,json,hashlib,subprocess,os,gzip
ap=argparse.ArgumentParser()
for key in ['build','parent19','parent3','manifest','mathlib','lake','out']:ap.add_argument('--'+key,type=Path,required=True)
a=ap.parse_args();d=a.build;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
j=json.loads(a.manifest.read_text());im=d/'imports';nodes={};checks={}
for p in [a.parent3,a.parent19]:
    prior=json.loads(p.read_text())['records']
    for n,v in prior.items():
        row=dict(source=v['source_sha256'],artifact=None,deps={b['module']:b['sha256'] for b in v['dependencies']},physical=v['physical'],nonblank=v['nonblank'])
        if n in nodes:assert nodes[n]==row,n
        nodes[n]=row
env={k:os.environ[k] for k in ('HOME','PATH','TMPDIR','LANG','LC_ALL') if k in os.environ};env['LEAN_PATH']=str(im)
env['LEAN_PATH']=subprocess.check_output([a.lake,'env','printenv','LEAN_PATH'],cwd=a.mathlib,env=env,text=True).strip()
actual={}
for n,v in j.items():
    rec,=[r for f in d.glob(n+'-*/record.json') if (r:=json.loads(f.read_text()))['status']=='pass']
    src=Path(rec['snapshot']);assert sha(src)==v['source_sha256']==rec['source_sha256']
    assert sha(im/(n+'.olean'))==v['artifact_sha256']==rec['artifact_sha256']
    deps={}
    for f in subprocess.check_output([a.lake.with_name('lean'),'--deps',src],cwd=a.mathlib,env=env,text=True).splitlines():
        p=Path(f)
        if (im/p.name).exists() and p.resolve()==(im/p.name).resolve():deps[p.stem]=sha(p)
        else:assert p.resolve().is_relative_to(a.lake.resolve().parent.parent) or p.resolve().is_relative_to(a.mathlib.resolve()),f
    assert rec['compile_warning_free'] and set(rec['axioms'])<={'propext','Quot.sound','Classical.choice'}
    actual[n]=rec
    nodes[n]=dict(source=sha(src),artifact=sha(im/(n+'.olean')),deps=deps,physical=v['physical'],nonblank=v['nonblank'])
@cache
def closure(n):
    ret={n}
    for k,expected in nodes[n]['deps'].items():
        assert sha(im/(k+'.olean'))==expected,(n,k)
        ret.update(closure(k))
    return ret
for n,r in actual.items():
    bound=closure(n)-{n}
    assert all(r['imports'][k]==sha(im/(k+'.olean')) for k in bound)
    checks[n]=dict(source=r['source_sha256'],artifact=r['artifact_sha256'],owned=r['owned_declarations'],actual=len(bound),available=len(r['imports']),axioms=r['axioms'])
    assert r['owned_declarations']==j[n]['owned']
members=closure('RehomeSequenceMain')
summary=dict(roots={'RehomeSequenceMain':dict(modules=len(members),physical=sum(nodes[n]['physical'] for n in members),nonblank=sum(nodes[n]['nonblank'] for n in members))},checks=checks,totals={k:sum(v[k] for v in checks.values()) for k in ['owned','available','actual']},fresh_physical=sum(j[n]['physical'] for n in j))
(a.out/'check.json').write_text(json.dumps(summary,indent=2)+'\n')
(a.out/'bindings.json.gz').write_bytes(gzip.compress(json.dumps({n:r['imports'] for n,r in actual.items()},sort_keys=True).encode(),mtime=0))
(a.out/'dependencies.json.gz').write_bytes(gzip.compress(json.dumps({n:nodes[n] for n in sorted(members)},sort_keys=True).encode(),mtime=0))
print(summary['totals'],summary['roots'])
