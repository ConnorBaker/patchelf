"""Recover the archived 151131 VM from verified facet matches in a later flat warm donor."""
import gzip,hashlib,json,os,subprocess
from pathlib import Path
def recover(here,donor,out,sdk):
    repo=next(p.parent for p in here.parents if p.name=='research')
    parent=here.parents[1]/'ordinary-source/parent-vm.json.gz'
    expected=json.load(gzip.open(parent));native=json.load(gzip.open(here.parents[3]/'bindings.json.gz'))
    out.mkdir();lib=out/'lib';src=out/'src';src.mkdir()
    def read_git(rev,f):return subprocess.check_output(['git','-C',repo,'show',rev+':'+f])
    def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
    (out/'version').write_bytes(read_git(expected['source'],'version'))
    assert digest(sdk/'lean')==native['sdk']
    done=set();rest=set(expected['facets']);built=[]
    while rest:
        ready=sorted(n for n in rest if set(native['modules'][n]['direct'])<=done);assert ready
        for n in ready:
            rel=n.replace('.','/');fs=expected['facets'][n]
            (lib/rel).parent.mkdir(parents=True,exist_ok=True)
            if all(digest(donor/(rel+e))==h for e,h in fs.items()):
                for e in fs:os.link(donor/(rel+e),lib/(rel+e))
            else:
                f=src/(rel+'.lean');f.parent.mkdir(parents=True,exist_ok=True)
                f.write_bytes(read_git(expected['source'],'lean/'+rel+'.lean'))
                assert digest(f)==native['modules'][n]['source']
                subprocess.run([sdk/'lean','-DwarningAsError=true','-o',lib/(rel+'.olean'),rel+'.lean'],
                               cwd=src,env=os.environ|{'LEAN_PATH':str(lib)},check=True)
                built.append(n)
            assert all(digest(lib/(rel+e))==h for e,h in fs.items()),n
            done.add(n);rest.remove(n)
    return built
