"""Rebuild either comparison from a frozen 5e3a flat Main prefix. No native build."""
import argparse, gzip, hashlib, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path
sys.dont_write_bytecode=True
import cases, renames

here=Path(__file__).resolve().parent
src='5e3a40a8221b9acfb6f83bdb227619f14e4bec78'
digest=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def verify(repo,flat,sdk,variant):
    ledger=json.loads(gzip.decompress((here.parent.parents[2]/'main.json.gz').read_bytes()))
    old=json.loads((here.parent/'bindings.json').read_text())['changed']
    assert digest(sdk/'lean')==ledger['sdk']['lean']
    mods=ledger['modules']
    names=['Patchelf.CLI.PathOccurrences']
    if variant=='shared': names+=['Patchelf.CLI.RenameNames']
    names+=['Patchelf.CLI.Flags','Patchelf.Main']
    for n,m in mods.items():
        assert n in names or not set(names).intersection(m['direct']), 'unrebuilt dependent '+n
    with tempfile.TemporaryDirectory(prefix='checked-reached-') as tmp:
        w=Path(tmp);lib=w/'lean';lib.mkdir();env={**os.environ,'LEAN_PATH':str(lib),'PATH':str(sdk)+':'+os.environ['PATH']}
        def run(*args,cwd=lib):return subprocess.check_output(args,cwd=cwd,env=env,text=True)
        for n,m in mods.items():
            name=n.replace('.','/')
            for ext,expected in m['facets'].items():
                key=name+ext;f=flat/key
                assert digest(f)==old.get(key,expected),key
                if n in names:continue
                out=lib/key;out.parent.mkdir(parents=True,exist_ok=True)
                try:os.link(f.resolve(),out)
                except OSError:shutil.copyfile(f,out)
        for n in names:
            f=lib/(n.replace('.','/')+'.lean');f.parent.mkdir(parents=True,exist_ok=True)
            f.write_bytes(subprocess.check_output(['git','-C',repo,'show',src+':lean/'+f.relative_to(lib).as_posix()]))
        (w/'version').write_bytes(subprocess.check_output(['git','-C',repo,'show',src+':version']))
        run('patch','-p1','-i',str(here/(variant+'.patch')),cwd=w)
        rebuilt={}
        for n in names:
            k=n.replace('.','/')
            deps=[Path(s) for s in run(sdk/'lean','--deps',k+'.lean').splitlines()]
            actual=sorted(d.relative_to(lib).with_suffix('').as_posix().replace('/','.') for d in deps if d.is_relative_to(lib))
            assert actual==sorted(mods[n]['direct']), (n,actual)
            run(sdk/'lean','-DwarningAsError=true','-o',k+'.olean',k+'.lean')
            rebuilt[n]={ext:digest(lib/(k+ext)) for ext in ['.lean',*mods[n]['facets']]}
        expected=json.loads((here/'bindings.json').read_text())[variant]
        assert rebuilt==expected['rebuilt']
        if variant=='shared':
            run(sdk/'lean','-DwarningAsError=true',here/'Compat.lean')
            shutil.copyfile(here/'Original.lean',w/'Original.lean')
            run(sdk/'lean','-DwarningAsError=true','-o','Original.olean','Original.lean',cwd=w)
            assert digest(w/'Original.olean')==expected['kernel']
            subprocess.run([sdk/'leanchecker','Original'],cwd=w,env={**env,'LEAN_PATH':str(w)+':'+str(lib)},check=True)
            audit=subprocess.check_output([sdk/'lean','-DwarningAsError=true',here/'Audit.lean'],cwd=w,env={**env,'LEAN_PATH':str(w)+':'+str(lib)},text=True).strip()
            assert audit=='audited 13 declarations'
            assert renames.compare(flat,lib,sdk)==expected['renames']
        else:
            p=subprocess.run([sdk/'lean',here/'Compat.lean'],env=env,capture_output=True)
            assert p.returncode and b'Insufficient number of fields' in p.stdout
        result=cases.cases(lib,sdk)
        assert result==json.loads((here/'cases.json').read_text())
        return dict(variant=variant,rebuilt=len(names),kernel=expected.get('kernel'),publicExact=36,originalFirsts=4,emptyBacking=12)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for arg in ['repo','flat','sdk']:p.add_argument('--'+arg,required=True,type=Path)
    p.add_argument('--variant',choices=['shared','state'],default='shared')
    a=p.parse_args();print(json.dumps(verify(a.repo.resolve(),a.flat.resolve(),a.sdk.resolve(),a.variant),indent=2))
