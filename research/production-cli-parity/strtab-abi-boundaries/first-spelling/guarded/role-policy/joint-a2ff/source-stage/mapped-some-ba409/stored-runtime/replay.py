import argparse,hashlib,json,os,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser()
for n in ['production','research','sdk']:p.add_argument('--'+n,type=Path,required=True)
p.add_argument('--case',action='append',nargs=2,default=[])
a=p.parse_args()
here=Path(__file__).resolve().parent
prod=a.production.resolve(); sdk=a.sdk.resolve(); research=a.research.resolve()
commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=prod,text=True).strip()
if commit!='ba409658e258ab1f15f7b4905f749b9c9407d891':raise ValueError(commit)
with tempfile.TemporaryDirectory(prefix='patchelf-stored-cert-') as tmp:
    dest=Path(tmp)
    lib=prod/'.lake/build/lib/lean'
    for x in (lib/'Patchelf').rglob('*'):
        local=dest/x.relative_to(lib)
        if x.is_dir(): local.mkdir(exist_ok=True,parents=True)
        elif x.is_file():
            local.parent.mkdir(exist_ok=True,parents=True);local.symlink_to(x)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,lib,prod/'.lake/packages/Cli/.lake/build/lib/lean'])))
    for m in json.loads((here/'modules.json').read_text()):
        base=here if m['root']=='here' else research
        src=base/m['path'];data=src.read_bytes()
        if hashlib.sha256(data).hexdigest()!=m['sha256']:raise ValueError(src)
        rel=m['module'].replace('.','/')
        (dest/(rel+'.lean')).write_bytes(data)
        subprocess.run([sdk/'bin/lean','-DwarningAsError=true','-o',rel+'.olean',rel+'.lean'],cwd=dest,env=env,check=True)
    for filename,text in a.case:
        subprocess.run([sdk/'bin/lean','--run','RunStored.lean',Path(filename).resolve(),text],cwd=dest,env=env,check=True)
