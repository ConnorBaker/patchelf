"""Rebuild the changed reverse import closure on the factored reader and exercise real runFlags."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, re, runpy, shutil, struct, subprocess as sp, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE=Path(__file__).resolve().parent
DISPATCH=HERE.parent
SCHEDULE=DISPATCH.parent
READER=SCHEDULE/'role-election/reader-factoring'
REFERENCE=json.loads(gzip.decompress((READER/'bindings.json.gz').read_bytes()))
SOURCE_WIRE=runpy.run_path(str(DISPATCH/'source-wire/replay.py'))
ROOTS=['SelectedPackage','Publication','Canonical','Secondary','Patchelf.Main']
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def save(records): return gzip.compress((json.dumps(records,sort_keys=True,indent=1)+'\n').encode(),mtime=0)
def relative(n): return n.replace('.','/')
def cone(graph,roots):
    s=set()
    def visit(n):
        if n in s:return
        s.add(n)
        for k in graph[n]['direct']:visit(k)
    for n in roots:visit(n)
    return s
def measure(graph,names):
    return [len(names),sum(graph[n]['physical'] for n in names),sum(len(graph[n]['direct']) for n in names)]
def linked(src,dst):
    try:os.link(src.resolve(),dst)
    except OSError:shutil.copyfile(src,dst)
def build(sdk,base,work):
    u=work/'final';u.mkdir()
    prior=REFERENCE['modules'];graph={n:dict(r) for n,r in prior.items()}
    for n,r in prior.items():
        rel=relative(n);d=u/rel;d.parent.mkdir(parents=True,exist_ok=True)
        for ext,h in r['facets'].items():
            f=base/(rel+ext);assert digest(f)==h,(n,ext)
            linked(f,u/(rel+ext))
        src=base/(rel+'.lean')
        if src.is_file():
            assert digest(src)==r['source'],n
            shutil.copyfile(src,u/(rel+'.lean'))
        else:assert n in ('Cli.Basic','Cli.Extensions'),n
    env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(u))
    def call(*cmd,extra=None):
        p=sp.run(cmd,cwd=u,env=env|(extra or {}),capture_output=True,text=True)
        if p.returncode:raise RuntimeError((cmd,p.stdout,p.stderr))
        return p.stdout,p.stderr
    (work/'version').write_bytes(sp.check_output(['git','-C',HERE,'show','15113183:version']))
    for f in [DISPATCH/'typed.patch',HERE/'reader.patch']:call('patch','-s','-p1','-i',f)
    wire=work/'wire';wire.mkdir();SOURCE_WIRE['materialize'](wire)
    added={}
    for n in SOURCE_WIRE['ORDER']:added[n]=wire/(n+'.lean')
    for n in ['ObjectFrames','ObjectOriginal','ObjectAcquisition']:added[n]=DISPATCH/'nonempty-object'/(n+'.lean')
    for n in ['PackagePrepared','SelectedPackage','Secondary','Canonical']:added[n]=HERE/(n+'.lean')
    added['Choice']=DISPATCH/'Choice.lean'
    for n,src in added.items():
        shutil.copyfile(src,u/(n+'.lean'))
        deps=re.findall(r'^import (?:all )?([A-Za-z0-9_.]+)',src.read_text(),re.M)
        graph[n]={'direct':sorted(d for d in deps if d in prior or d in added),'facets':{}}
    live=cone(graph,ROOTS)
    actual=live&set(prior)
    changed={n for n in actual if (f:=u/(relative(n)+'.lean')).exists() and digest(f)!=prior[n]['source']}
    dirty=changed|(live&set(added))
    while more:={n for n in live if set(graph[n]['direct'])&dirty}-dirty:dirty|=more
    for n in dirty:
        for ext in graph[n]['facets']:(u/(relative(n)+ext)).unlink(missing_ok=True)
    def one(n):
        rel=relative(n);src=u/(rel+'.lean')
        deps=call(sdk/'lean','--deps',rel+'.lean')[0].splitlines()
        ds=sorted({'.'.join(Path(d).relative_to(u).with_suffix('').parts) for d in deps if Path(d).is_relative_to(u)})
        assert ds==graph[n]['direct'],(n,ds,graph[n]['direct'])
        call(sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',rel+'.olean',rel+'.lean')
        graph[n]=dict(direct=ds,source=digest(src),physical=len(src.read_bytes().splitlines()),
            facets={ext:digest(u/(rel+ext)) for ext in (prior[n]['facets'] if n in prior else ['.olean'])})
    todo=dirty.copy()
    with ThreadPoolExecutor(max_workers=3) as pool:
        while todo:
            done=sorted(n for n in todo if not set(graph[n]['direct'])&todo)
            assert done
            list(pool.map(one,done));todo-=set(done)
    # Original.lean and Patchelf.Main both export a standalone main.
    # The contractual roots import the same normal CLI.Flags and check jointly.
    call(sdk/'leanchecker','--fresh','Patchelf.Main')
    audit=(base/'AuditJoined.lean').read_text() if (base/'AuditJoined.lean').exists() else (SCHEDULE/'returned-file/Audit.lean').read_text()
    audit=re.sub(r'^import (?:Publication|Applied)$','\n'.join('import '+n for n in ROOTS if n != 'Patchelf.Main'),audit,flags=re.M)
    contracts=cone(graph,ROOTS[:-1])
    names=sorted(n for n in contracts if not n.startswith(('Cli.','Patchelf.')) or n in dirty)
    audit=re.sub(r'^  let ns := .*$', '  let ns := ['+','.join('`'+n for n in names)+']',audit,flags=re.M)
    (u/'Review.lean').write_text(audit)
    checked=call(sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o','Review.olean','Review.lean')[0].strip()
    call(sdk/'leanchecker','--fresh','Review')
    return u,call,dict(modules={n:graph[n] for n in sorted(live)},roots={n:measure(graph,cone(graph,[n])) for n in ROOTS},
        current=measure(graph,live),jointContracts=measure(graph,contracts),baseline=measure(prior,cone(prior,['Patchelf.Main','Publication'])),
        recompiled=sorted(dirty),audited=checked)

def controls(u,call,work):
    checks={}
    for n in ['Original','AcquireWindow','Transaction','Try','Run']:
        cmd=['lean','-DwarningAsError=true','-DmaxHeartbeats=200000',n+'.lean']
        try:call(*cmd)
        except RuntimeError as e:
            if n!='Run' or 'ByteArray → ByteArray → Except String (Option ByteArray)' not in str(e):raise
            checks[n]='raw proposal callback rejected'
        else:checks[n]='passes'
    assert checks==json.loads((HERE/'prior-clients.json').read_text())
    make=runpy.run_path(str(DISPATCH/'package.py'))['make']
    path=make(SCHEDULE.parents[2],work/'package');src=path.read_bytes()
    assert hashlib.sha256(src).hexdigest()=='59970b29a50c9ec71263f52982192389855b3e58edaf4c67ed98873d584f19ea'
    shutil.copyfile(HERE/'Cases.lean',u/'Cases.lean')
    result={}
    for i,j in [(8,8),(8,30),(30,8),(30,30)]:
        b=bytearray(src);struct.pack_into('<Q',b,448,i);struct.pack_into('<Q',b,560,j)
        f=path.with_name(f'pair-{i}-{j}');f.write_bytes(b)
        out,err=call('lean','-DwarningAsError=true','-DmaxHeartbeats=200000','Cases.lean',extra={'SELECTION_FIXTURE':str(f)})
        got=Path(str(f)+'.out').read_bytes();wanted=bytes(b)
        if i==30:wanted=(src[:448]+bytes([8])+src[449:]) if j==8 else b'before'
        assert got==wanted
        result[f'{i},{j}']=[out.strip().splitlines(),err.strip(),hashlib.sha256(got).hexdigest()]
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sdk',type=Path);p.add_argument('base',type=Path)
    p.add_argument('--product',action='store_true',help='reconstruct the factored parent from the authenticated 15113183 product')
    args=p.parse_args();sdk=args.sdk.resolve();base=args.base.resolve()
    assert digest(sdk/'lean')==REFERENCE['sdk']
    with tempfile.TemporaryDirectory(prefix='package-selection-check-') as d:
        work=Path(d)
        if args.product:
            prev=runpy.run_path(str(READER/'replay.py'))
            old,_,rows=prev['PARENT']['prepare'](work/'old',sdk,base,False);assert rows==prev['OLD']
            base=prev['build'](sdk,work/'reader',old)
        u,call,records=build(sdk,base,work)
        assert records==json.loads(gzip.decompress((HERE/'bindings.json.gz').read_bytes()))
        assert controls(u,call,work)==json.loads((HERE/'controls.json').read_text())
        print(records['current'],records['audited'])
