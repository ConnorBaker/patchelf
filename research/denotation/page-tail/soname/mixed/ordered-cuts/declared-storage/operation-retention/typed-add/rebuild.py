"""Rebuild changed Main interfaces from Git and run all local public controls without AOT."""
import gzip, hashlib, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path
sys.dont_write_bytecode=True
import verify,controls,shared,activations
from importlib.util import spec_from_file_location,module_from_spec
here=Path(__file__).resolve().parent
spec=spec_from_file_location('anchor_cases',here/'symbol-start/cases.py');cases=module_from_spec(spec);spec.loader.exec_module(cases)

def go(repo,cli,donor,sdk,native,variant='note-and-positions'):
    ledger=json.load(gzip.open(here.parents[1]/'normal-native-d11194a45/main.json.gz'))
    proof=json.load(gzip.open(here/'bindings.json.gz'))[variant]
    final=proof['revision']
    assert hashlib.sha256((sdk/'lean').read_bytes()).hexdigest()==ledger['sdk']['lean']
    assert hashlib.sha256(native.read_bytes()).hexdigest()==ledger['native']
    expected=json.load(gzip.open(here/'controls.json.gz'))
    with tempfile.TemporaryDirectory(prefix='typed-add-7558-') as tmp:
        d=Path(tmp); src=d/'src';lib=d/'compiled';src.mkdir();lib.mkdir()
        for n,row in ledger['modules'].items():
            path=Path(*n.split('.'));dst=lib/path;dst.parent.mkdir(exist_ok=True,parents=True)
            if n in proof['changed']:continue
            for facet,digest in row['facets'].items():
                a=donor/(str(path)+facet);b=Path(str(dst)+facet)
                assert hashlib.sha256(a.read_bytes()).hexdigest()==digest
                try:os.link(a.resolve(),b)
                except OSError:shutil.copyfile(a,b)
        (d/'version').write_bytes(subprocess.check_output(['git','-C',repo,'show',final+':version']))
        order=['Patchelf.CLI.Maps','Patchelf.CLI.RenameNames','Patchelf.Elf.InitialLoadTail','Patchelf.CLI.Flags','Patchelf.Main']
        env=dict(os.environ,LEAN_PATH=str(lib),PATH=str(sdk)+os.pathsep+os.environ.get("PATH",""))
        for n in order:
            name=str(Path(*n.split('.')));p=src/(name+'.lean');p.parent.mkdir(exist_ok=True,parents=True)
            p.write_bytes(subprocess.check_output(['git','-C',repo,'show',final+':lean/'+name+'.lean']))
            subprocess.run([sdk/'lean','-DwarningAsError=true','-o',lib/(name+'.olean'),name+'.lean'],cwd=src,env=env,check=True)
        actual=verify.audit(repo,cli,donor,lib,src,sdk,final)
        assert actual==proof, 'rebuilt compiler bindings differ'
        out={'finalWidths':controls.run(lib,sdk,native),'finalShared':shared.test(lib,sdk/'lean'),
             'finalActivations':activations.go(lib,sdk/'lean',native),'finalVariants':cases.run(sdk,{'checked':lib})}
        for k,v in out.items():assert json.loads(json.dumps(v))==expected[k],k
        if variant=='native-activation':
            for name,path in [('PlacePost',here.parent/'original-load-tail/fibers/PlacePost.lean'),('Elide',here/'Elide.lean')]:
                shutil.copyfile(path,src/(name+'.lean'))
                subprocess.run([sdk/'lean','-DwarningAsError=true','-o',lib/(name+'.olean'),name+'.lean'],cwd=src,env=env,check=True)
            subprocess.run([sdk/'leanchecker','Elide'],cwd=src,env=env,check=True)
        return dict(revision=final,closure=actual['closure'],observations={k:len(v) for k,v in out.items()})

if __name__=='__main__':
    paths=[Path(x).resolve() for x in sys.argv[1:6]]
    print(json.dumps(go(*paths,*sys.argv[6:]),indent=2))
