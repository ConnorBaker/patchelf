"""Rebuild the consumer and source proof on the verified ordinary-first product."""
import argparse, concurrent.futures, gzip, hashlib, json, os, pathlib, runpy, shutil, subprocess, tempfile, sys

HERE=pathlib.Path(__file__).resolve().parent
FIRST=HERE.parent
SELECTION=FIRST.parents[1]
ELECTION=SELECTION.parents[1]/'role-election'
GRAPH=json.load(gzip.open(HERE/'bindings.json.gz'))['modules']
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def product(n): return n.startswith(('Patchelf.','Cli.'))
def path(n): return n.replace('.','/')
def materialize(flat):
    parent=runpy.run_path(str(ELECTION/'replay.py'))
    wire=runpy.run_path(str(SELECTION.parent/'source-wire/replay.py'))
    wire['materialize'](flat)
    names={n for n in GRAPH if not product(n)}|{'Accepted','Publication'}
    for n in names:
        file=n+'.lean';dst=flat/file
        if n in wire['ORDER']:continue
        if n in parent['OURS']:data=(ELECTION/file).read_bytes()
        elif n in ('RowPair','SectionRun','SectionPair','StoredSections'):data=(parent['SECTIONS']/file).read_bytes()
        elif n in parent['PREFLIGHT']['ORDER']:data=parent['PREFLIGHT']['source'](n).encode()
        elif n in parent['MAPPED']['RECORD']['modules']:data=parent['MAPPED']['source'](n)
        else:
            candidates=[HERE/file,FIRST/file,FIRST/'progress'/file,SELECTION/file,
                        SELECTION.parent/'nonempty-object'/file]
            src=next((f for f in candidates if f.is_file()),None)
            if src is None:raise RuntimeError('missing source '+n)
            data=src.read_bytes()
        dst.write_bytes(data)
    for patch in [ELECTION/'reader-factoring/clients.patch',SELECTION/'reader.patch',HERE/'source.patch']:
        subprocess.run(['patch','-s','-p1','-i',patch],cwd=flat,check=True)

def verify_product(sdk,parent,flat,cli):
    repo=next(p for p in HERE.parents if p.name=='research').parent
    assert sha(sdk/'lean')==json.load(gzip.open(ELECTION/'reader-factoring/bindings.json.gz'))['sdk']
    env=os.environ|{'LEAN_PATH':str(flat)}
    def verify(n):
        rel=path(n)+'.lean'
        f=parent/rel
        if f.is_file(): data=f.read_bytes()
        elif n.startswith('Cli.'):data=(cli/rel).read_bytes()
        else:data=subprocess.check_output(['git','-C',repo,'show','15113183:lean/'+rel])
        assert hashlib.sha256(data).hexdigest()==GRAPH[n]['source'],n
        dst=flat/rel;dst.write_bytes(data)
        lines=subprocess.check_output([sdk/'lean','--deps',rel],cwd=flat,env=env,text=True).splitlines()
        actual=sorted({'.'.join(pathlib.Path(i).relative_to(flat).with_suffix('').parts) for i in lines if pathlib.Path(i).is_relative_to(flat)})
        assert actual==GRAPH[n]['direct'],(n,actual,GRAPH[n]['direct'])
    with concurrent.futures.ThreadPoolExecutor(4) as pool:list(pool.map(verify,[n for n in GRAPH if product(n)]))

def run(sdk,parent,upstream,work,timing,cli):
    flat=work/'upper';flat.mkdir()
    materialize(flat)
    env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(flat)}
    todo=set()
    for n,r in GRAPH.items():
        base=path(n)
        f=flat/(base+'.lean')
        if product(n):
            f.parent.mkdir(parents=True,exist_ok=True)
            for ext,want in r['facets'].items():
                g=parent/(base+ext);assert sha(g)==want,(n,ext)
                try:os.link(g.resolve(),flat/(base+ext))
                except OSError:shutil.copyfile(g,flat/(base+ext))
            g=parent/(base+'.lean')
            if g.exists():assert sha(g)==r['source'],n
        else:
            assert sha(f)==r['source'],n
            todo.add(n)
    verify_product(sdk,parent,flat,cli)
    def build(n):
        f=flat/(n+'.lean');r=GRAPH[n]
        imports=subprocess.check_output([sdk/'lean','--deps',f.name],cwd=flat,env=env,text=True).splitlines()
        got=sorted({'.'.join(pathlib.Path(i).relative_to(flat).with_suffix('').parts) for i in imports if pathlib.Path(i).is_relative_to(flat)})
        assert got==r['direct'],(n,got,r['direct'])
        if n in ['Qualified','Benchmark','Exercise']:return
        subprocess.run([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',f.name],cwd=flat,env=env,check=True,stdout=subprocess.DEVNULL)
        for ext,want in r['facets'].items():assert sha(f.with_suffix(ext))==want,(n,ext)
    with concurrent.futures.ThreadPoolExecutor(3) as ex:
        while todo:
            now=sorted(n for n in todo if not (set(GRAPH[n]['direct'])&todo))
            assert now;list(ex.map(build,now));todo.difference_update(now)
    for n in ['Meaning','SelectedPackage','PackageResult']:
        subprocess.run([sdk/'leanchecker','--fresh',n],cwd=flat,env=env,check=True)
    files=work/'files';runpy.run_path(str(FIRST.parent/'replay.py'))['fixtures'](files)
    recipe=runpy.run_path(str(FIRST/'cases.py'))
    installed=json.loads((recipe['PARENT']['SCHEDULE'].parent/'installed-provider.json').read_text())['results']['original']
    fixtures=[('two',files/'pkg/main.so','sampled'),('prefix',files/'prefix.so','A'*96),
              ('missing',files/'pkg/main.so','not-stored-anywhere'),('libz',pathlib.Path(installed['registered'])/'libz.so.1','$ORIGIN/new')]
    domains={}
    for label,original,text in fixtures:
        for flag in ['bare','keep']:
            val='|'.join([str(original),str(work/'out'),text,flag])
            r=subprocess.run([sdk/'lean','Qualified.lean'],cwd=flat,env=env|{'QUALIFIED':val},capture_output=True,text=True)
            domains[label+'-'+flag]=[r.returncode,r.stdout.splitlines()[:1]]
    assert domains==json.loads((HERE/'domains.json').read_text())
    result=runpy.run_path(str(HERE/'controls.py'))['execute'](sdk,work,str(flat),HERE,upstream,files,timing)
    times=result.pop('inProcessNs')
    assert result==json.loads((HERE/'controls.json').read_text())
    if timing:print(json.dumps(times))
    print('PASS',len(GRAPH),'modules, three kernels, eight original decisions, ordinary and upstream cases')
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    for name in ['sdk','ordinary_first','upstream']:ap.add_argument(name,type=pathlib.Path)
    ap.add_argument('--cli',type=pathlib.Path,default=next(p for p in HERE.parents if p.name=='research').parent/'lean/.lake/packages/Cli')
    ap.add_argument('--timing',action='store_true');a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='enrolled-result-') as w:
        run(a.sdk.resolve(),a.ordinary_first.resolve(),a.upstream.resolve(),pathlib.Path(w),a.timing,a.cli.resolve())
