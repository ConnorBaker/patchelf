"""Exercise each real policy, combined setter and complete emitted-byte observation."""
import argparse, ast, hashlib, json, os, subprocess, sys, tempfile
from pathlib import Path
from fixtures import fixtures, elected, runtime_name
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'runtime-runpath-choice-independent'))
from elf_refs import decode
p=argparse.ArgumentParser()
for n in ('lake','mathlib','imports','source','bin','out'):
    p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args()
work=Path(tempfile.mkdtemp(prefix='independent symbol choice ',dir=a.out.resolve()))
main=a.source.resolve()/'SymbolRunpathMain.lean'
sha=lambda b: hashlib.sha256(b).hexdigest()
env={k:v for k,v in os.environ.items() if k in ('PATH','HOME','LANG','LC_ALL','TMPDIR')}
env['LEAN_PATH']=str(a.imports.resolve())
lake=a.lake.resolve()
env['LEAN_PATH']=subprocess.check_output([lake,'env','printenv','LEAN_PATH'],cwd=a.mathlib.resolve(),env=env,text=True).strip()
def invoke(*words):
    r=subprocess.run([lake.with_name('lean'),'-DmaxHeartbeats=200000','-DwarningAsError=true','--run',main,*words],
                     cwd=work,env=env,capture_output=True,text=True,timeout=120)
    assert 'warning:' not in r.stdout+r.stderr
    return r
files={'apt':'83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01',
       'bluetooth-sendto':'3d5253cf914dc5fc2f750fa91bd21b4dbb9fce71a7c604a1c26443e6bb9b9124',
       'true':'a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88'}
base={}
for n,h in files.items():
    base[n]=(a.bin/n).read_bytes();assert sha(base[n])==h
data=fixtures(base['apt'])
data.update({n:b for n,b in base.items() if n!='apt'})
records={'read':{},'cases':{}}
def source(n): return n+' input.elf'
def observe(file):
    r=invoke('read',file)
    if r.returncode: return None,r.stderr.strip()
    groups=ast.literal_eval(r.stdout.replace('false','False').replace('true','True'))
    paths,rest,names=groups
    display=lambda refs:[[n,bytes(v).hex()] for n,v in refs]
    actual=[display(paths),display(rest),[bytes(v).hex() if named else None for named,v in names]]
    seen=(work/file).read_bytes(); refs=decode(seen)[1]
    oracle=[[r for r in refs if r[0] in (15,29)],[r for r in refs if r[0] not in (15,29)],elected(seen)]
    assert actual==oracle,(file,actual,oracle)
    return actual,None
for n,b in data.items():
    file=source(n);(work/file).write_bytes(b)
    seen,error=observe(file)
    refused=n in ('split-owner','split-link','same-address-table')
    assert (error is not None)==refused,(n,error)
    if refused:
        try: elected(b)
        except ValueError: pass
        else: raise ValueError('oracle admitted '+n)
    records['read'][n]=dict(sha256=sha(b),observation=seen,error=error)
for name in ('no-name','nonzero-empty','duplicate','swap','non-name-column','other-address-table'):
    obs=records['read'][name]['observation']; baseobs=records['read']['pristine']['observation']
    assert obs[:2]==baseobs[:2]
    assert (obs[2]==baseobs[2])==(name in ('non-name-column','other-address-table'))
assert records['read']['no-name']['observation'][2][3] is None and records['read']['nonzero-empty']['observation'][2][3]==''
cases=[('both','pristine','libc.so.6',True,True),('tail','pristine','$ORIGIN/lib',False,True),
       ('empty','pristine','',True,True),('stored','bluetooth-sendto','$ORIGIN/../lib',True,False),
       ('neither','true','$ORIGIN/lib',False,False),('stored-alias','nonzero-empty','libc.so.6',True,False),
       ('fresh-alias','fresh-alias','$ORIGIN/lib',False,False),('short','short-count','$ORIGIN/lib',False,True),
       ('table-split','split-owner','$ORIGIN/lib',False,False),('pool-split','split-link','$ORIGIN/lib',False,False)]
for case,n,text,can_store,can_fresh in cases:
    file=source(n);b=data[n];old=records['read'][n]['observation']
    preferred='stored' if can_store else 'fresh' if can_fresh else None
    record={'source':n,'request_hex':text.encode().hex(),'expect':preferred,'outputs':{}}
    for policy,expected in [('stored',can_store),('fresh',can_fresh),('set',bool(preferred))]:
        dest=f'{case} {policy} result.elf'
        sentinel=b'untouched output';(work/dest).write_bytes(sentinel)
        r=invoke(policy,file,dest,text); assert (r.returncode==0)==expected,(case,policy,r.stderr)
        row=dict(exit=r.returncode,stdout=r.stdout.strip(),stderr=r.stderr.strip())
        ans=(work/dest).read_bytes()
        if expected:
            target,err=observe(dest);assert err is None and target==[[[29,text.encode().hex()]],old[1],old[2]]
            row.update(sha256=sha(ans),read_sha256=sha(json.dumps(target).encode()))
            if case=='short':
                ann=runtime_name(ans,3);assert ann==text.encode().hex()
                row['outside_prefix_runtime_symbol3']=ann
        else: assert ans==sentinel
        record['outputs'][policy]=row
    if preferred:
        assert record['outputs']['set']['sha256']==record['outputs'][preferred]['sha256']
        assert record['outputs']['set']['stdout'].endswith('.'+preferred)
    if case=='both': assert record['outputs']['stored']['sha256']!=record['outputs']['fresh']['sha256']
    assert (work/file).read_bytes()==b
    records['cases'][case]=record
    print(case,flush=True)
(work/'review.json').write_text(json.dumps(records,indent=2)+'\n')
print(work/'review.json')
