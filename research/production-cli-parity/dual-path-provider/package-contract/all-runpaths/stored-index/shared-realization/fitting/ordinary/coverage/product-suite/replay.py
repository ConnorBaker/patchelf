"""Rebuild the pinned ELF test fixtures and check the archived outcome with an already-built editor."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

sys.dont_write_bytecode = True
import suite

HERE = Path(__file__).resolve().parent
FIXTURES = Path('/tmp/patchelf-c6-suite-yIs0vx3G')
ZSH = Path('/tmp/patchelf-production-suite-mo5suxcq')
KIT = Path.home()/'.cache/patchelf-research/retired-experiments/suite-native-parents-20261120'
REFERENCE = KIT/'linked-inputs/direct/reference-patchelf'

def extract(repo, rev, paths, dst):
    data=subprocess.check_output(['git','-C',repo,'archive',rev,*paths])
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        tar.extractall(dst,filter='data')

def prepare(stage, repo, source):
    up=FIXTURES/'up';build=FIXTURES/'build'
    up.mkdir();build.mkdir();(stage/'local').mkdir()
    extract(repo,suite.UPSTREAM,[],up)
    extract(repo,source,['lean/tests','tests'],stage/'local')
    subprocess.run(['sh','bootstrap.sh'],cwd=up,check=True)
    subprocess.run([up/'configure'],cwd=build,check=True)
    subprocess.run(['make','-C','tests','-j6','check-TESTS','TESTS='],cwd=build,check=True)
    (build/'src').mkdir(exist_ok=True)
    (stage/'up').symlink_to(up)
    for tool in ['run-parity','trace-cli']:
        f=tool+'.py'
        (stage/f).write_bytes(subprocess.check_output(['git','-C',repo,'show','b060aa6f:research/production-cli-parity/'+f]))
    subprocess.run([sys.executable,KIT/'recover.py',stage/'tools','completion-tools/prefix/bin/zsh',
               'completion-tools/prefix/lib/zsh','completion-tools/prefix/share/zsh','usr/bin/qemu-x86_64-static'],check=True)
    (ZSH/'completion-tools').symlink_to(stage/'tools/completion-tools')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('repo',type=Path)
    p.add_argument('editor',type=Path,help='Candidate executable or the matching compressed executable')
    a=p.parse_args()
    repo=a.repo.resolve();editor=a.editor.resolve()
    record=json.load(gzip.open(HERE/'suite.json.gz'))
    with tempfile.TemporaryDirectory(prefix='force-pool-suite-replay-') as work:
        stage=Path(work)
        if editor.suffix=='.zst':
            with (stage/'editor').open('wb') as dest:
                subprocess.run(['zstd','-qdc',editor],stdout=dest,check=True)
            editor=stage/'editor';editor.chmod(0o555)
        assert suite.digest(editor)==record['native']
        FIXTURES.mkdir()
        try:
            ZSH.mkdir()
            try:
                prepare(stage,repo,record['source'])
                current=suite.suite(stage,repo,editor,record['source'],record['native'])
                assert current==record
            finally:
                shutil.rmtree(ZSH)
        finally:
            shutil.rmtree(FIXTURES)
        subprocess.run([sys.executable,HERE/'corpus.py',editor,REFERENCE,record['native'],stage/'corpus.json'],check=True)
        assert json.loads((stage/'corpus.json').read_text())==json.load(gzip.open(HERE/'corpus.json.gz'))

if __name__=='__main__':
    main()
