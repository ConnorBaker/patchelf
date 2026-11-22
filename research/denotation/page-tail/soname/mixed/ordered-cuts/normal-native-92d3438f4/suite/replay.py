"""Replay the normal named suites or the installed comparison on the archived native."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
repo=Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
cov=repo/'research/production-cli-parity/dual-path-provider/package-contract/all-runpaths/stored-index/shared-realization/fitting/ordinary/coverage'
sys.path.insert(0,str(cov/'product-suite'))
import corpus,replay as kit,suite
def load(path):return json.loads(gzip.decompress(path.read_bytes()))
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('mode',choices=['named','installed'])
    args=parser.parse_args()
    repo=Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
    old=load(repo/'research/production-cli-parity/dual-path-provider/package-contract/all-runpaths/stored-index/shared-realization/fitting/ordinary/coverage/pool-source/index/selected/flag-publication/prepared-choice/from-original/winner/declared-validity-validator-reuse/product-7a3a11569/product-75e2eee56/suite/suite.json.gz')
    expected=load(here/'suite.json.gz')
    with tempfile.TemporaryDirectory(prefix='validate-native-suite-') as tmp:
        stage=Path(tmp);ed=stage/'editor'
        with ed.open('wb') as f:
            subprocess.run(['zstd','-qdc',Path.home()/'.cache/patchelf-research/verified-native'/expected['native']/'patchelf.zst'],stdout=f,check=True)
        assert suite.digest(ed)==expected['native']; ed.chmod(0o555)
        if args.mode=='installed':
            out=stage/'installed.json'
            corpus.main(cov,ed,kit.REFERENCE,expected['native'],out)
            assert json.loads(out.read_text())==load(here/'installed.json.gz')
            return
        kit.FIXTURES.mkdir()
        try:
            kit.ZSH.mkdir()
            try:
                kit.prepare(stage,repo,expected['source'])
                code=(cov/'product-suite/suite.py').read_text()
                mark='    assert digest(editor)==expected_sha';assert code.count(mark)==1
                ns={'__name__':'matched','PREVIOUS':old}
                exec(compile(code.replace(mark,'    baseline=PREVIOUS\n'+mark),'suite.py','exec'),ns);ns['BASE']=expected['source']
                got=ns['suite'](stage,repo,ed,expected['source'],expected['native'])
                assert all(v==expected[k] for k,v in got.items() if k!='priorSource')
            finally:shutil.rmtree(kit.ZSH)
        finally:shutil.rmtree(kit.FIXTURES)
if __name__=='__main__':main()
