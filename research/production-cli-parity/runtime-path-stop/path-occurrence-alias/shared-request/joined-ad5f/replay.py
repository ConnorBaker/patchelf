"""Verify a supplied ad5f VM prefix and compile the occurrence comparison in a disposable directory."""
import argparse, gzip, hashlib, json, os, runpy, shutil, subprocess, sys, tempfile
from pathlib import Path
packet = Path(__file__).resolve().parent
ap = argparse.ArgumentParser()
for name in ('repo','prefix','sdk'):
    ap.add_argument('--'+name,type=Path,required=True)
ap.add_argument('--proof-only',action='store_true',help='skip the package effect controls')
a = ap.parse_args()
repo, prefix, sdk = map(Path.resolve, (a.repo,a.prefix,a.sdk))
def grab(commit,name):
    return subprocess.check_output(['git','-C',repo,'show',commit+':'+name])
def execute(cmd, cwd, env, **kw):
    return subprocess.run(cmd,cwd=cwd,env=env,check=True,**kw)
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
shared = 'research/production-cli-parity/runtime-path-stop/path-occurrence-alias'
parent = 'research/production-cli-parity/foreign-official-mips-pages'
baseline_path = next(p for p in subprocess.check_output(
    ['git','-C',repo,'ls-tree','-r','--name-only','dc3c4a96d'],text=True).splitlines()
    if p.endswith('/joined-0834265e/shared-placement/bindings.json.gz'))
with tempfile.TemporaryDirectory() as tmp:
    d = Path(tmp)
    w = d/'lean'
    w.mkdir()
    (d/'version').write_bytes(grab('ad5f4ea96','version'))
    env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ['PATH'],LEAN_PATH=str(w))
    baseline = d/'baseline.json.gz'
    baseline.write_bytes(grab('dc3c4a96d',baseline_path))
    old=json.loads(gzip.decompress(baseline.read_bytes()))
    new=json.loads(gzip.decompress((packet/'main.json.gz').read_bytes()))
    for m in new:
        s=Path(*m.split('.'));o=old[m]
        for ext,h in {'.lean':o['source'],'.olean':o['artifact'],**o['facets']}.items():
            f=s.with_suffix(ext);p=prefix/f;t=w/f
            assert sha(p)==h, p
            t.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(p,t)
    execute(['git','apply','--no-index',packet/'candidate.patch'],d,env)
    execute([sys.executable,packet/'reverse.py',w,sdk,baseline],d,env)
    execute([sys.executable,packet/'verify.py',w,baseline,sdk,d/'actual.json.gz'],d,env)
    assert json.loads(gzip.decompress((d/'actual.json.gz').read_bytes()))==new
    for leaf in ['Law.lean','WriterLaw.lean','Fused.lean','KernelInventory.lean','Grid.lean','Process.lean']:
        shutil.copyfile(packet/leaf,d/leaf)
    env['LEAN_PATH']=str(d)+os.pathsep+str(w)
    env['OCCURRENCE_ANCESTOR']=str(prefix)
    for leaf in ['Law','WriterLaw','Fused']:
        execute([sdk/'lean','-DwarningAsError=true','-o',leaf+'.olean',leaf+'.lean'],d,env)
        assert sha(d/(leaf+'.olean'))==json.loads((packet/'proof-bindings.json').read_text())[leaf]['artifact']
    execute([sdk/'leanchecker','Fused'],d,env)
    summary=execute([sdk/'lean','-DwarningAsError=true','KernelInventory.lean'],d,env,capture_output=True).stdout
    assert summary==(packet/'metadata.log').read_bytes()
    if a.proof_only:
        print('Exact full project ledger, all three proof artifacts and independent kernel passed')
        sys.exit(0)
    # Use the original fixture builder up through its independently executable sources.
    builder=grab('3ba97ff8',shared+'/replay.py').decode().split('report = {}')[0]
    (d/'generate.py').write_text(builder)
    execute([sys.executable,'generate.py','/bin/true','/bin/true',d/'fixtures'],d,env)
    s=d/'historical.py'
    s.write_bytes(grab('8204d06a8',shared+'/shared-request/check.py'))
    fun=runpy.run_path(str(s))
    fun['numbered_sources'](d/'fixtures',d/'pairs')
    (d/'fixtures/duplicate').write_bytes(fun['duplicate_dynamic'](d/'fixtures/soname-disjoint'))
    goal=d/'Goal.lean';goal.write_bytes(grab('8204d06a8',shared+'/shared-request/Goal.lean'))
    for label,lib in [('b-out',prefix),('c-out',w)]:
        e=dict(env,LEAN_PATH=str(lib));out=d/label;out.mkdir()
        for name in ['one','two','new']:
            (out/name).symlink_to(d/'fixtures'/name)
        with (d/(label+'.log')).open('w') as log:
            execute([sdk/'lean','--run','Grid.lean',d,out],d,e,stdout=log)
        seen=execute([sdk/'lean','--run',goal,d/'fixtures/duplicate','$ORIGIN/new/../new'],d,e,capture_output=True).stdout
        assert seen==(packet/'goal-work.txt').read_bytes()
    execute([sys.executable,packet/'compare.py',d],d,env,stdout=subprocess.DEVNULL)
    print('142 modules, exact source/facets/edges, kernel, both growth diagnostics and 160 paired write comparisons passed')
