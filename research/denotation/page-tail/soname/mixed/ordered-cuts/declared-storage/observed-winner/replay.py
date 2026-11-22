"""Materialize the two published source contracts and replay their common unforced observation."""
from pathlib import Path
import argparse, concurrent.futures, gzip, hashlib, json, os, shutil, subprocess, sys, tempfile

HERE=Path(__file__).resolve().parent
P=HERE.parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(P/'extended-public'))
import replay as extended

def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def read(f):return json.load(gzip.open(f))
def rel(n):return Path(*n.split('.')).with_suffix('.lean')
def invoke(argv,cwd,env):
    r=subprocess.run(argv,cwd=cwd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if r.returncode:raise RuntimeError(f'{argv}: {r.stdout}')
    return r.stdout.strip()
def replay(sdk,donor,shortlist=None):
    with tempfile.TemporaryDirectory(prefix='patchelf-observed-command-') as name:
        t=Path(name)
        extended.sources(t,donor)
        working=t/'current';working.mkdir()
        record=read(HERE/'bindings.json.gz')
        for n,m in record['modules'].items():
            f=rel(n);dest=working/f;dest.parent.mkdir(exist_ok=True,parents=True)
            candidates=[HERE/f,*[t/area/f for area in ('sealed','unforced','actual','native')]]
            src=next((x for x in candidates if x.is_file() and sha(x)==m['source']),None)
            if n in ('ClassEarlier','ClassDecision'):
                src=t/'actual'/f
            elif n in ('Prepared','BareBytes','Argv','Recovery','ReachedCommit'):
                src=t/'unforced'/f
            assert src is not None,n
            dest.write_bytes(src.read_bytes())
        invoke(['patch','-p0','--quiet','-i',HERE/'shared.patch'],working,os.environ)
        invoke(['patch','-p0','--quiet','-i',HERE/'imports.patch'],working,os.environ)
        for n,m in record['modules'].items():
            assert sha(working/rel(n))==m['source'],n
        env=os.environ|{'LEAN_PATH':str(working),'PATH':str(sdk)+':'+os.environ['PATH']}
        normal=read(P/'normal-native-d11194a45/main.json.gz')['modules']
        done=set();left=set(record['modules']);compiled=set()
        for n in set(normal)&left:
            for ext,h in normal[n]['facets'].items():
                src=(donor/rel(n)).with_suffix(ext);assert sha(src)==h
                dst=(working/rel(n)).with_suffix(ext)
                if dst.parent.stat().st_dev==src.stat().st_dev:os.link(src,dst)
                else:shutil.copyfile(src,dst)
            done.add(n)
        left-=done
        def build(n):
            f=rel(n);m=record['modules'][n]
            deps=invoke([sdk/'lean','--deps',f],working,env).splitlines()
            assert sorted({'.'.join(Path(k).relative_to(working).with_suffix('').parts) for k in deps if Path(k).is_relative_to(working)})==m['direct'],n
            invoke([sdk/'lean','--root=.','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',f.with_suffix('.olean'),f],working,env)
            assert sha((working/f).with_suffix('.olean'))==m['olean'],n
        with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
            while left:
                ready=sorted(n for n in left if set(record['modules'][n]['direct'])<=done);assert ready
                list(pool.map(build,ready));left-=set(ready);done.update(ready);compiled.update(ready)
        invoke([sdk/'leanchecker',*record['checked']],working,env)
        invoke([sdk/'lean','-DwarningAsError=true',HERE/'Audit.lean'],working,env)
        if shortlist:
            import runpy
            assert runpy.run_path(str(HERE/'cases.py'))['check'](t/'cases',sdk,working,shortlist)==json.loads((HERE/'controls.json').read_bytes())
        print(len(compiled),'research/diagnostic modules checked')
if __name__=='__main__':
    x=argparse.ArgumentParser(description=__doc__);x.add_argument('sdk',type=Path);x.add_argument('donor',type=Path)
    x.add_argument('--native',type=Path,help='also replay both actual winners and the supplied scalar-policy control')
    a=x.parse_args();replay(a.sdk.resolve(),a.donor.resolve(),a.native.resolve() if a.native else None)
