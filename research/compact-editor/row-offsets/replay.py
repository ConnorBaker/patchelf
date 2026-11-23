"""Recreate three source trees in a temporary directory and check each comparison."""
import gzip
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
NAMES = ('Header', 'Interpreter', 'Stack')


def apply_patch(path, mode):
    subprocess.run(['patch', '-s', '-p1'], cwd=path, check=True,
                   input=gzip.decompress((HERE/(mode+'.patch.gz')).read_bytes()))


def main():
    lean = shutil.which('lean')
    if not lean or '4.29.1' not in subprocess.check_output([lean,'--version'],text=True):
        raise SystemExit('Put the Lean 4.29.1 SDK bin on PATH')
    with tempfile.TemporaryDirectory(prefix='elf-row-offsets-') as tmp:
        record = Path(tmp)/'record'
        (record/'Editor').mkdir(parents=True)
        for n in NAMES:
            name = 'Editor/'+n+'.lean'
            (record/name).write_bytes(subprocess.check_output(
                ['git','-C',ROOT,'show','38f2f16ec:editor/'+name]))
        apply_patch(record, 'record')
        for mode in ('named','direct'):
            path = Path(tmp)/mode
            shutil.copytree(record,path)
            shutil.copyfile(HERE/'Same.lean',path/'Same.lean')
            apply_patch(path,mode)
            env = dict(os.environ, LEAN_PATH=str(path))
            for n in ['Editor/Header','Editor/Stack','Same']:
                subprocess.run([lean,'-DwarningAsError=true','-o',n+'.olean',n+'.lean'],
                               cwd=path,check=True,env=env)
            subprocess.run(['leanchecker','--fresh','Same'], cwd=path,check=True,env=env)
            print(mode, [len((path/'Editor'/(n+'.lean')).read_bytes().splitlines()) for n in NAMES])


if __name__ == '__main__':
    main()
