"""Verify the stored path constructor and apply it to an ELF or run the package tests."""
import argparse
import hashlib
import json
import os
import subprocess as sp
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path[:0] = [str(here.parent), str(here.parent/'independent-readers')]
from product import product
from graph import graph

args = argparse.ArgumentParser(description=__doc__)
args.add_argument('sdk',type=Path)
args.add_argument('--lower',type=Path)
mode = args.add_mutually_exclusive_group()
mode.add_argument('--record',action='store_true')
mode.add_argument('--apply','--apply-stored',nargs=3,metavar=('SOURCE','RPATH','DESTINATION'),help='apply the certified stored path edit')
mode.add_argument('--apply-tag',nargs=3,metavar=('SOURCE','RPATH','DESTINATION'),help='apply the certified tag-only edit')
options = args.parse_args()
sdk = options.sdk.resolve()
repo = Path(sp.check_output(['git','rev-parse','--show-toplevel'],cwd=here,text=True).strip())
base = Path('research/production-cli-parity/dual-path-provider')
old = '2be342edbe823b40a4f82661d99a322d0b20e437'
def archive(pin,path):
    return sp.check_output(['git','-C',repo,'show',f'{pin}:{base/path}'])

with tempfile.TemporaryDirectory(prefix='stored-package-replay-') as tmp:
    d=Path(tmp); work=d/'work'; work.mkdir()
    lower=options.lower.resolve() if options.lower else d/'product'
    env=os.environ|{'LEAN_PATH':os.pathsep.join(map(str,[work,lower])),'PATH':str(sdk)+':'+os.environ['PATH']}
    def run(*argv,**kwargs):
        return sp.run(argv,env=env,cwd=work,capture_output=True,check=True,**kwargs)
    product(repo,sdk,lower,json.loads((here.parent/'bindings.json').read_bytes()),not options.lower,env)
    for n in ['Selected','Runtime','Qualify','Election','Decode','SourceAction','Package']:
        parent=n in ['Selected','Runtime','Qualify']
        sub='normalize/selector' if n=='Selected' else 'package-contract/retag' if parent else 'package-contract/all-runpaths'
        (work/(n+'.lean')).write_bytes(archive(old if parent else '83a98b768',f'{sub}/{n}.lean'))
    run('patch','-s','-p1',input=archive('c417e2003','package-contract/all-runpaths/independent-readers/two-indices.patch'))
    if operands := options.apply or options.apply_tag:
        shared=here/'shared-realization'
        for n in ('RowEdit','Stored'):
            (work/(n+'.lean')).write_bytes(archive('f04c68c2f',f'package-contract/all-runpaths/stored-index/{n}.lean'))
        run('patch','-s','-p1','-i',shared/'shared.patch')
        entry='StoredFile' if options.apply else 'TagFile'
        for n in ('ApplyFile',entry):
            (work/(n+'.lean')).write_bytes((shared/(n+'.lean')).read_bytes())
        ledger=json.loads((shared/'joint.json').read_bytes()) | json.loads((shared/'file.json').read_bytes())
        needed={}
        def compile_entry(n):
            if n in needed:return
            for dep in ledger[n]['deps']:compile_entry(dep)
            if not n.startswith('Patchelf.'):run(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
            needed[n]=ledger[n]
        compile_entry(entry)
        assert graph([entry],sdk,work,lower)==needed
        run(sdk/'leanchecker',entry)
        src,wanted,dst=operands
        raise SystemExit(sp.run([sdk/'lean','--run',work/(entry+'.lean'),Path(src).resolve(),wanted,Path(dst).absolute()],
                                cwd=work,env=env).returncode)
    leaves=['RowEdit','Stored','Apply','Bench']
    for n in leaves:
        (work/(n+'.lean')).write_bytes((here/(n+'.lean')).read_bytes())
    for n in ['Selected','Runtime','Qualify','Election','Decode','SourceAction','Package',*leaves]:
        run(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
    run(sdk/'lean','-c','Stored.c','Stored.lean')
    generated=(work/'Stored.c').read_text()
    body=generated.split('l_PackageRpath_Stored_construct(lean_object* x_1,',1)[1].split('\nLEAN_EXPORT ',1)[0]
    assert ' = l_PackageRpath_Stored_pickImpl(' in body
    for n in ['Package','Stored','RowEdit']:run(sdk/'leanchecker',n)
    ledger=graph(['Stored','Package'],sdk,work,lower)
    if options.record:(here/'bindings.json').write_text(json.dumps(ledger,indent=2)+'\n')
    assert ledger==json.loads((here/'bindings.json').read_text())
    from fixture import generate
    cases=json.loads(run(sys.executable,here/'cases.py',sdk,work/'Apply.lean').stdout)
    assert cases==json.loads((here/'results.json').read_bytes())
    fixture=d/'dso';fixture.mkdir()
    generate(fixture)
    trials=[]
    for src,wanted,ok in [('control','$ORIGIN',True),('split','$ORIGIN',True),('path','$ORIGIN',False),('path','RIGIN',True)]:
        dest=fixture/'edited';dest.write_bytes(b'sentinel')
        p=sp.run([sdk/'lean','--run',work/'Apply.lean',fixture/src,wanted,dest],env=env,cwd=work,capture_output=True)
        assert (p.returncode==0)==ok,(src,wanted,p.stderr)
        if not ok:assert dest.read_bytes()==b'sentinel'
        else:
            child=os.environ|{'LD_LIBRARY_PATH':str(fixture)} if wanted=='RIGIN' else {'LC_ALL':'C'}
            result=sp.check_output([sys.executable,'-c','import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).value())',dest],env=child)
            assert result.strip()==b'37'
        trials.append([src,wanted,p.returncode,hashlib.sha256(dest.read_bytes()).hexdigest()])
    if options.record:(here/'two-role.json').write_text(json.dumps(trials,indent=2)+'\n')
    assert trials==json.loads((here/'two-role.json').read_bytes())
    bash=Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash')
    for w,needle in [('/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib','some 28076'),
                     ('lib','some 28134'),('impossible-pkg-stored-index','none')]:
        measured=run(sdk/'lean','--run','Bench.lean',bash,w,text=True).stdout
        assert 'lookup '+needle+' pool 28261' in measured
        assert ('published size 1178480' in measured)==(needle!='none')
        print(measured.strip())
    print('3 kernels, 8 moved-package cases, 4 independent-roster cases, 3 installed Bash queries passed')
