"""Replay both kernel bindings and the bounded AArch64 case 77 observations."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
BASE = '3e473afcfd361dc43eea17ae489b2db0a63924bc'
NATIVE = '2c06f848fd7d1d265eee0a40aa4ce70f90815f2d4ca44a3f12550a327725190b'
TARGET = '646f96039618c7275d55f877a98cd98bab0969501b7f69b99d81edde35838d76'
SIZES = [0, 2048, 16384, 131072, 1048576]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def run(args):
    sdk = args.sdk.resolve()
    ledger = json.loads(gzip.decompress((HERE/'lower.json.gz').read_bytes()))
    with tempfile.TemporaryDirectory(prefix='mapped-support-') as stage:
        work = Path(stage)
        old, new = work/'old', work/'new'
        old.mkdir()
        new.mkdir()
        def call(cwd, *cmd, seconds=60):
            env = os.environ | {'PATH': str(sdk)+os.pathsep+os.environ['PATH'], 'LEAN_PATH': str(cwd)}
            return subprocess.check_output(cmd,cwd=cwd,env=env,text=True,timeout=seconds)
        def build(cwd, rel):
            rel = Path(rel)
            call(cwd, sdk/'lean','-DwarningAsError=true','-o',rel.with_suffix('.olean'),rel)
        def materialize(n):
            rel = Path(*n.split('.')).with_suffix('.lean')
            target = old/rel
            if target.exists():
                return
            rec = ledger[n]
            for d in rec['direct']:
                materialize(d)
            target.parent.mkdir(parents=True,exist_ok=True)
            data = subprocess.check_output(['git','show',BASE+':lean/'+str(rel)],cwd=HERE)
            assert digest(data) == rec['hashes']['.lean']
            target.write_bytes(data)
            if args.lower:
                donor = args.lower.resolve()/rel
                for ext, sha in rec['hashes'].items():
                    value = donor.with_suffix(ext).read_bytes()
                    assert digest(value)==sha,(n,ext)
                    if ext!='.lean': target.with_suffix(ext).write_bytes(value)
            else:
                build(old,rel)
            direct = [str(p.relative_to(old).with_suffix('')).replace('/','.')
                      for p in map(Path,call(old,sdk/'lean','--deps',rel).splitlines()) if p.is_relative_to(old)]
            assert sorted(direct)==sorted(rec['direct']),n
        materialize('Patchelf.Elf.ClassObjects')
        for p in old.rglob('*'):
            if p.is_file():
                dest = new/p.relative_to(old)
                dest.parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(p,dest)
        rel = Path('Patchelf/Elf/ClassObjects.lean')
        call(new,'patch','--batch','-p2','-i',HERE/'hull.patch')
        assert digest((new/rel).read_bytes())==TARGET
        build(new,rel)
        for cwd, names, root in [(old,['Hull','Range','Exact'],'Exact'),(new,['Hull','Binding'],'Binding')]:
            for name in names:
                source = name+'.lean'
                shutil.copyfile(HERE/source,cwd/source)
                build(cwd,source)
            call(cwd,sdk/'leanchecker',root)
        assert (old/'Hull.olean').read_bytes()==(new/'Hull.olean').read_bytes()
        print('Both kernels passed with byte-identical common Hull interface.',flush=True)
        if not (args.vm or args.native):return
        with tarfile.open(HERE.parent/'masked-section-layout/fixtures.tar.gz') as archive:
            base=archive.extractfile('inputs/base').read()
        assert digest(base)=='0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0'
        (work/'base').write_bytes(base)
        if args.native:
            exe = args.native.resolve()
            if exe.suffix=='.zst':
                tmp = work/'editor'
                with tmp.open('wb') as out:
                    subprocess.run(['zstd','-dqc',exe],stdout=out,check=True)
                tmp.chmod(0o755)
                exe=tmp
            assert digest(exe.read_bytes())==NATIVE
            call(work,sys.executable,HERE/'profile.py',work,exe,work/'base')
            got=json.loads((work/'profile.json').read_text())
            want=json.loads((HERE/'native.json').read_text())
            for x,y in zip(got,want,strict=True):
                x.pop('elapsed');y.pop('elapsed')
                assert x==y,x
            print('Five ordinary native outputs and both activation reads matched.',flush=True)
            if args.repeat: print(call(work,sys.executable,HERE/'repeat.py',work,exe),end='')
        if args.vm:
            materialize('Patchelf.Elf.MappedPathSet')
            shutil.copyfile(HERE/'Profile.lean',old/'Profile.lean')
            cmd = [sdk/'lean','-DwarningAsError=true','--run','Profile.lean']
            assert call(old,*cmd)==(HERE/'controls.txt').read_text()
            shutil.copyfile(HERE/'Narrow.lean',old/'Narrow.lean')
            narrow = call(old,sdk/'lean','-DwarningAsError=true','--run','Narrow.lean')
            assert [line.split()[:2] for line in narrow.splitlines()]==[[tag,'128'] for tag in ['old','hull','hull','old']]
            print(narrow,end='',flush=True)
            prev = json.loads((HERE/'helper.json').read_text())
            for n in SIZES:
                f=work/f'i{n}'
                f.write_bytes(base+bytes(n))
                readings=[]
                for tag in ('old','hull'):
                    count,ns,spans=call(old,*cmd,f,'1424',tag,seconds=12).split(' ',2)
                    assert int(count)==prev[str(n)]['oldIterations'] and json.loads(spans)==prev[str(n)]['spansByRole']
                    readings.append(round(int(ns)/1e6,3))
                print('added bytes',n,'old/hull VM milliseconds',*readings,flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('sdk',type=Path,help='Lean 4.29.1 bin directory')
    ap.add_argument('--lower',type=Path,help='optional source/facet-bound flat donor')
    ap.add_argument('--vm',action='store_true',help='run original elected-role comparisons')
    ap.add_argument('--native',type=Path,help='selected AArch64 3e executable or .zst archive')
    ap.add_argument('--repeat',action='store_true',help='repeat native timings in randomized order')
    run(ap.parse_args())
