"""Rebuild the 3785 layout/observer join and check the ordinary FORCE fixtures."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess as sp
import tempfile

HERE=Path(__file__).resolve().parent
PREVIOUS=runpy.run_path(str(HERE.parent/'replay.py'))
REPO=PREVIOUS['REPO']
NORMAL=PREVIOUS['PRODUCT']
HISTORY=REPO/'research/production-cli-parity/nix-occupied-version-slot/interior-application/table-placement/growing-command-model/sources.json.gz'
HIST=['NoteMemoryView','ReadWindow','Fields','HeaderProjection','TableProjection','OSMeaning','OSReopen']
NEW=['LayoutTable','OriginalTable','LayoutWindow','VisibleHeader','LayoutPayload','LayoutCommit']
CASES={'40':(40,1),'43':(43,1),'hid':(39,1),'empty':(40,0),'whole':(40,8)}

def sha(b): return hashlib.sha256(b).hexdigest()

def sources(up):
    PREVIOUS['stage'](up)
    hist=json.loads(gzip.decompress(HISTORY.read_bytes()))
    for n in HIST:
        text=sp.check_output(['git','-C',REPO,'cat-file','blob',hist[n]['blob']],text=True)
        if n=='OSMeaning': text=text.replace('import OriginalGap\n','')
        if n=='OSReopen': text=text[:text.index('private theorem congruent')]+'end FixedOrigin.OS\n'
        (up/(n+'.lean')).write_text(text)
    for f in HERE.glob('*.lean'): shutil.copyfile(f,up/f.name)

def fixture_gen(installed):
    geom=runpy.run_path(str(PREVIOUS['CHOICE'].parent/'replay.py'))
    original=installed.read_bytes()
    assert sha(original)==geom['SOURCE']
    clean=geom['zero_comment'](original)
    phoff=struct.unpack_from('<Q',clean,32)[0]
    stride,count=struct.unpack_from('<HH',clean,54)
    rows=[struct.unpack_from('<IIQQQQQQ',clean,phoff+i*stride) for i in range(count)]
    dynamic,=[r for r in rows if r[0]==2]
    rpath,=[i for i in range(dynamic[2],dynamic[2]+dynamic[5],16) if struct.unpack_from('<Q',clean,i)[0]==15]
    cases=CASES|{'dyn':(rpath+8,8),'eof':(len(clean),0),'past':(len(clean)+1,0)}
    return {k:geom['with_os'](clean,pos,n) for k,(pos,n) in cases.items()}

def audit_driver(name, up, run, sdk):
    code=(HERE/'Audit.lean').read_text().replace('import LayoutCommit','import '+name)
    start=code.index('    if [');end=code.index('].contains', start)
    file=up/('Audit'+name+'.lean')
    file.write_text(code[:start]+'    if [`'+name+code[end:])
    return run(sdk/'lean','-DwarningAsError=true',file).strip()

def measured(sdk,lo,up,record,installed):
    sdk,lo,up=(p.resolve() for p in (sdk,lo,up))
    env=os.environ|dict(LEAN_PATH=f'{up}:{lo}',PATH=f"{sdk}:{os.environ['PATH']}")
    def run(*cmd,cwd=up):
        return sp.check_output(cmd,cwd=cwd,env=env,text=True,stderr=sp.STDOUT)
    assert 'version 4.29.1' in run(sdk/'lean','--version')
    native=json.loads(gzip.decompress(NORMAL.read_bytes()))
    assert native['source']=='3785b44c44e0c120ba7bfdfa451eff0ca2d25cad'
    baseline=json.loads((HERE.parent/'results.json').read_text())
    assert sha(NORMAL.read_bytes())==baseline['nativeLedger']
    g=native['modules']
    def deps(n,r):
        rel=Path(*n.split('.')).with_suffix('.lean')
        ps = [Path(s).resolve() for s in run(sdk/'lean','--deps',rel,cwd=r).splitlines()]
        out=[]
        for p in ps:
            if p.is_relative_to(sdk.parent/'lib/lean'):continue
            which=lo if p.is_relative_to(lo) else up
            name=p.relative_to(which).with_suffix('').as_posix().replace('/','.')
            assert p.is_file() and (which/Path(*name.split('.')).with_suffix('.olean'))==p
            out.append(name)
        return sorted(set(out))
    def closure(n,records):
        seen=set()
        def visit(k):
            if k in seen:return
            seen.add(k)
            for d in records[k]['direct']:visit(d)
        visit(n)
        return seen
    graph={}
    def original(n):
        f=lo/Path(*n.split('.')).with_suffix('.lean')
        rec=g[n]
        assert sha(f.read_bytes())==rec['sourceSHA']
        for ext,d in rec['facets'].items():assert sha(f.with_suffix(ext).read_bytes())==d
        assert deps(n,lo)==sorted(rec['direct'])
        return n,dict(lines=rec['physical'],direct=sorted(rec['direct']),source=rec['sourceSHA'],facets=rec['facets'])
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        graph.update(dict(pool.map(original,sorted(closure('Patchelf.CLI.Flags',g)))))
    order=PREVIOUS['NAMES']+HIST+NEW+['Survey','OverlayCase','Measure']
    for n in order:
        f=up/(n+'.lean')
        ds=deps(n,up); assert set(ds)<=graph.keys(),(n,ds)
        run(sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',n+'.olean',n+'.lean')
        h=sha(f.read_bytes()); oh=sha(f.with_suffix('.olean').read_bytes())
        if n in PREVIOUS['NAMES']:
            ref=baseline['proofs'][n]; assert (h,oh,ds)==(ref['source'],ref['olean'],sorted(ref['direct']))
        facets = {ext: sha(f.with_suffix(ext).read_bytes())
                  for ext in ('.olean', '.olean.private', '.olean.server', '.ir')
                  if f.with_suffix(ext).is_file()}
        graph[n]=dict(lines=len(f.read_bytes().splitlines()),source=h,facets=facets,direct=ds)
    for n in HIST+NEW+['Survey','OverlayCase','Measure']:
        assert not run(sdk/'leanchecker',n)
    audit=run(sdk/'lean','-DwarningAsError=true','Audit.lean').strip()
    driver_audit={n:audit_driver(n,up,run,sdk) for n in ['Survey','OverlayCase','Measure']}
    cost={}
    for n in ['Patchelf.CLI.Flags','FirstCandidate','LayoutCommit','LayoutPayload','Survey','Measure']:
        ns=closure(n,graph)
        cost[n]=dict(modules=len(ns),lines=sum(graph[k]['lines'] for k in ns),edges=sum(len(graph[k]['direct']) for k in ns))
    rows={}
    for name,data in fixture_gen(installed).items():
        (up/('src'+name)).write_bytes(data)
        stdout=run(sdk/'lean','-DwarningAsError=true','--run','Survey.lean','src'+name,'out'+name).strip().splitlines()
        assert 'qualified agrees true' in stdout[-2]
        rows[name]=dict(input=sha(data),layoutBytes=sha((up/('out'+name)).read_bytes()),logs=stdout)
    overlay=run(sdk/'lean','-DwarningAsError=true','--run','OverlayCase.lean','src43').strip().splitlines()
    out=dict(nativeSource=native['source'],nativeLedger=sha(NORMAL.read_bytes()),prior=sha(HISTORY.read_bytes()),
             audit=audit,driverAudit=driver_audit,cost=cost,cases=rows,constructedOverlay=overlay)
    if record:
        assert not (HERE/'results.json').exists()
        (HERE/'results.json').write_text(json.dumps(out,indent=2)+'\n')
        (HERE/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(graph,sort_keys=True).encode(),mtime=0))
    else:
        assert json.loads((HERE/'results.json').read_text())==out
        assert json.loads(gzip.decompress((HERE/'bindings.json.gz').read_bytes()))==graph
    print(audit,cost,sep='\n')
    return env

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for flag in ('sdk','product','installed'): p.add_argument('--'+flag,type=Path,required=True)
    p.add_argument('--compare',action='store_true',help='rebuild the larger ByteRoundtrip geometry proof on all eight inputs')
    p.add_argument('--timing',type=Path,help='write a fresh timing/heap report, separate from reproducible outputs')
    p.add_argument('--record',action='store_true',help=argparse.SUPPRESS)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='layout-os-') as tmp:
        up=Path(tmp);sources(up);env=measured(a.sdk,a.product,up,a.record,a.installed)
        if a.compare:
            rows=json.loads((HERE/'results.json').read_text())['cases']
            comp=runpy.run_path(str(HERE/'comparison.py'))['compare'](HERE,REPO,HISTORY,a.sdk.resolve(),a.product.resolve(),up,rows)
            assert comp==json.loads((HERE/'comparison.json').read_text())
        if a.timing:
            runpy.run_path(str(HERE/'benchmark.py'))['measure'](up,a.sdk.resolve(),env,a.timing.resolve())
