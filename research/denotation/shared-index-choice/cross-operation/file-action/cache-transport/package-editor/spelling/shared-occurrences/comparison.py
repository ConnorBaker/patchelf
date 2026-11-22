"""Check both exact singleton source and public preparation against the grouped realization."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent


def check(sdk, base, group):
    with TemporaryDirectory(prefix='patchelf-singleton-proof-') as temporary:
        work=Path(temporary)
        reference=(base/'Patchelf/Elf/PrivateNeededSpelling.lean').read_bytes()
        assert hashlib.sha256(reference).hexdigest()=='f48c3bc11259339bd337a03e34532f38b816b636058058815515aaf8d1201310'
        old=reference.replace(b'Patchelf.Elf.NeededSpelling',b'Patchelf.Elf.SingletonSpelling')
        assert hashlib.sha256(old).hexdigest()=='6c8885e0db84a6847dfe037f512b7400047bb0224b82ee553ba4d5a7f8172773'
        (work/'SingletonSpelling.lean').write_bytes(old)
        flags=(base/'Patchelf/CLI/Flags.lean').read_text()
        original=flags[flags.index('def spellingPreparation'):flags.index('/-- Execute the ordinary replacement with the package')]
        expected=original.replace('def spellingPreparation','def originalPreparation').replace('NeededSpelling.','SingletonSpelling.')
        assert expected in (HERE/'SingletonChoice.lean').read_text()
        for module in ('GroupChoice','SingletonChoice'):
            shutil.copyfile(HERE/(module+'.lean'),work/(module+'.lean'))
        env=dict(os.environ,LEAN_PATH=f'{work}:{group}',PATH=f"{sdk}:{os.environ['PATH']}")
        for mod in ('SingletonSpelling','GroupChoice','SingletonChoice'):
            subprocess.run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000',
                            '-o',mod+'.olean',mod+'.lean'],env=env,cwd=work,check=True)
        audit=work/'Compare.lean'
        audit.write_text('import GroupChoice\nimport SingletonChoice\n#print axioms fieldsRead\n'
                         '#print axioms SingletonComparison.offered\n#print axioms SingletonComparison.preparation\n')
        result=subprocess.check_output([sdk/'lean','-DwarningAsError=true','-o','Compare.olean',audit.name],
                                       env=env,cwd=work,text=True)
        lines=result.splitlines()
        assert len(lines)==3 and all(line.endswith('depends on axioms: [propext, Classical.choice, Quot.sound]') or
                                     line.endswith('depends on axioms: [propext, Quot.sound]') for line in lines),result
        print(result,end='')
        subprocess.run([sdk/'leanchecker','--fresh','Compare'],cwd=work,env=env,check=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('sdk','base','group'):parser.add_argument(name,type=Path)
    a=parser.parse_args()
    check(a.sdk.resolve(),a.base.resolve(),a.group.resolve())
