"""Reconstruct a flat VM proof tier using frozen Git sources and the pinned SDK."""
import argparse,gzip,hashlib,json,os,subprocess as sp
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('dest',type=Path,help='new empty build directory')
p.add_argument('repo',type=Path,help='patchelf Git checkout with comparison bundle unbundled')
p.add_argument('cli',type=Path,help='lean4-cli checkout containing 7802da01')
p.add_argument('sdk',type=Path,help='Lean 4.29.1 bin directory')
a=p.parse_args()
w=a.dest.resolve();w.mkdir(parents=True,exist_ok=True)
src=w/'src';lib=w/'lib';src.mkdir(exist_ok=True);lib.mkdir(exist_ok=True)
table=json.load(gzip.open(Path(__file__).resolve().parents[3]/'bindings.json.gz'))
sdk=a.sdk.resolve()
env=dict(os.environ,PATH=f"{sdk}:{os.environ['PATH']}",LEAN_PATH=str(lib))
def git(repo,rev,file):return sp.check_output(['git','-C',repo,'show',f'{rev}:{file}'])
def sha(b):return hashlib.sha256(b).hexdigest()
assert sha((sdk/'lean').read_bytes())==table['sdk']
(w/'version').write_bytes(git(a.repo,table['source'],'version'))
def obtain(n):
    f=n.replace('.','/')+'.lean'
    if n.startswith('Cli.'):return git(a.cli,table['Cli'],f)
    return git(a.repo,table['source'],'lean/'+f)
todo=dict(table['modules']);done={}
while todo:
    ready=sorted(k for k,v in todo.items() if all(dep in done for dep in v['direct']))
    assert ready,'cyclic or unbound project import'
    for name in ready:
        row=todo.pop(name);f=name.replace('.','/')
        text=obtain(name);assert sha(text)==row['source'],name
        target=src/(f+'.lean');target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(text)
        obj=lib/(f+'.olean');obj.parent.mkdir(parents=True,exist_ok=True)
        sp.run([sdk/'lean','-DwarningAsError=true','-o',obj,f+'.lean'],cwd=src,env=env,check=True)
        bindings=sp.check_output([sdk/'lean','--deps',f+'.lean'],cwd=src,env=env,text=True).splitlines()
        direct=sorted('.'.join(Path(dep).relative_to(lib).with_suffix('').parts) for dep in bindings if Path(dep).is_relative_to(lib))
        assert sorted(set(direct))==sorted(set(row['direct'])),(name,direct,row['direct'])
        done[name]={ext:sha((lib/(f+ext)).read_bytes()) for ext in row['facets']}
(w/'built.json').write_text(json.dumps({'source':table['source'],'facets':done},sort_keys=True))
expected=json.load(gzip.open(Path(__file__).with_name('parent-vm.json.gz')))
assert done==expected['facets'] and table['source']==expected['source'], 'reconstructed VM differs from published bindings'
