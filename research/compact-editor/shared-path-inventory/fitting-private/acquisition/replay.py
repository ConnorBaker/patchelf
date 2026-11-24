"""Compile both source laws and run the original AArch64 GNU provider controls."""
import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
REV = 'e846daf58679c90547a443ed5d2f94657217445a'
NATIVE = 'a5ab5a887cdbc286ccea85eb5177c00562f899b46dcdf7c54ba297ece3e0626d'
BATT = '4af7237d146261353907b06a01b6f3fc06cfa067'

def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)

def git(repo, *args):
    return run('git', '-C', repo, *args, stdout=subprocess.PIPE).stdout

def replay(work, args):
    product = args.product
    if not product:
        product = work/'editor'
        product.mkdir()
        run('tar','-xf','-','-C',product,input=git(ROOT,'archive',REV+':editor'))
        run('lake','build','patchelf','Editor.TerminalRow',cwd=product)
    for rel in git(ROOT,'ls-tree','-r','--name-only',REV+':editor').decode().splitlines():
        if rel.endswith(('.lean','.c')) and not rel.startswith('tests/'):
            assert (product/rel).read_bytes() == git(ROOT,'show',REV+':editor/'+rel), rel
    binary = product/'.lake/build/bin/patchelf'
    assert hashlib.sha256(binary.read_bytes()).hexdigest() == NATIVE
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[work,product/'.lake/build/lib/lean'])))
    formal = ['Batteries/Tactic/OpenPrivate','Frame','DirectFrame','Plan','Shape','Same','Check']
    batt = work/(formal[0]+'.lean')
    batt.parent.mkdir(parents=True)
    batt.write_bytes(git(args.batteries,'show',BATT+':'+formal[0]+'.lean'))
    frame = (HERE.parents[1]/'no-clobber/owner-move/source-proof/Frame.lean').read_bytes()
    assert hashlib.sha256(frame).hexdigest() == '34658a61e8d65307fcc225ab4e2cd44b432e7bd0f45a0b87192ebaab0c7d4c39'
    (work/'Frame.lean').write_bytes(frame)
    for module in ['DirectFrame','Plan','Same','Check']:
        shutil.copyfile(HERE/(module+'.lean'),work/(module+'.lean'))
    run('patch','-s','-o','Shape.lean','DirectFrame.lean',HERE/'traced.patch',cwd=work)
    for module in formal:
        run('lean','-o',module+'.olean',module+'.lean',cwd=work,env=env)
    run('leanchecker','--fresh','Same',cwd=work,env=env)
    spec=importlib.util.spec_from_file_location('fit_package', HERE.parent/'check.py')
    fixture=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fixture)
    fixture.providers(work)
    for label,delta,preserved in [('agree',0,36),('changed',8,111)]:
        src=work/(label+'.so')
        fixture.build(work,src,0,False,True)
        _,va,_,_=fixture.facts(src.read_bytes())
        fixture.build(work,src,va+delta,False,True)
        assert fixture.guest(src)==(17,preserved)
        proposal=work/'direct.so'
        validator=run('lean','--run','Check.lean',src,fixture.NEW,proposal,cwd=work,env=env,capture_output=True,text=True)
        assert validator.stdout.strip().endswith('true' if delta==0 else 'false'),validator.stdout
        proposal.chmod(0o755)
        assert fixture.guest(proposal)==(29,36 if delta==0 else 110)
        for keep in [False,True]:
            data=None
            for print_old in [False,True]:
                out=work/'public.so'
                out.write_bytes(b'preserved')
                flags=(['--no-clobber-old-sections'] if keep else [])+(['--print-rpath'] if print_old else [])
                result=subprocess.run([binary,*flags,'--set-rpath',fixture.NEW,'--output',out,src],capture_output=True)
                assert result.stdout==((fixture.OLD+'\n').encode() if print_old else b'')
                if keep and delta:
                    assert result.returncode==1 and b'retained reader' in result.stderr and out.read_bytes()==b'preserved'
                else:
                    assert result.returncode==0 and result.stderr==b'',result.stderr
                    assert (out.read_bytes()==proposal.read_bytes())==(delta==0)
                    assert run(binary,'--print-rpath',out,capture_output=True).stdout==(fixture.NEW+'\n').encode()
                    assert fixture.guest(out)==(29,preserved)
                    provider=work/'new/libfit.so'
                    provider.rename(work/'withdrawn')
                    assert fixture.guest(out) is None
                    (work/'withdrawn').rename(provider)
                if data is not None:
                    assert data==out.read_bytes()
                data=out.read_bytes()
            print(label,'keep',keep,'registered byte',preserved,validator.stdout.strip(),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--product',type=Path,help='use exact previously built product, authenticated against git and executable')
    parser.add_argument('--batteries',type=Path,default=Path.home()/'Packages/mathlib4/.lake/packages/batteries')
    with tempfile.TemporaryDirectory(prefix='fit-reads-') as t:
        replay(Path(t),parser.parse_args())
