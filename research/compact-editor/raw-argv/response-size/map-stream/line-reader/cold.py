"""Cold source closure checks; keep every generated product below the caller's private folder."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import tarfile
import tempfile

NATIVE = {
    'previous': 'c0cd89c792a3bcf487f6bdab3e6fd0c58be0b665003da4a8d60d67095d7d604a',
    'getline': 'ab289ac0db87d325c4758ab9754951a3d9b894d3c43beb688e8e5fe4fdcd5220',
    'ifstream': 'c3b969a48655184c71b58ea768010af0bac5f9d12e11f64aba2e86118ad364b6',
    'byte': '114741a188e370adf9ddabafcac70e057e1110a217d13e38ce0b135f1be8cacf',
}

def main(repo, target, evidence, batteries, kinds):
    rev='78b0b97facd9d0bc983b895e70ba3f2650751417'
    branch='4af7237d146261353907b06a01b6f3fc06cfa067'
    m=importlib.util.spec_from_file_location('measure',repo/'research/compact-editor/debug-source/stopped-view/source-projection/replay.py')
    audit=importlib.util.module_from_spec(m)
    m.loader.exec_module(audit)
    for kind in kinds:
        with tempfile.TemporaryDirectory(dir=target) as tmp:
            tmp=Path(tmp)
            arch=tmp/'editor.tar'
            audit.run('git','archive',rev,'-o',arch,'editor',cwd=repo)
            with tarfile.open(arch) as f:
                f.extractall(tmp,filter='data')
            arch.unlink()
            if kind!='previous':
                for patch in [kind+'.patch','tests.patch']:
                    audit.run('git','apply',evidence/patch,cwd=tmp)
            editor=tmp/'editor'
            dep=editor/'proofs/.lake/packages/batteries'
            dep.parent.mkdir(parents=True)
            assert audit.run('git','rev-parse','HEAD',cwd=batteries).decode().strip()==branch
            audit.run('git','clone','-q','--shared',batteries,dep)
            audit.run('git','checkout','-q',branch,cwd=dep)
            audit.run('lake','build','patchelf',cwd=editor)
            audit.run('lake','-d','proofs','build',cwd=editor)
            audit.run('lake','-d','proofs','env','leanchecker','--fresh','Audit',cwd=editor)
            test=tmp/'roots'
            test.mkdir()
            path=[test,editor/'proofs/.lake/build/lib/lean',editor/'.lake/build/lib/lean',dep/'.lake/build/lib/lean']
            env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,path)))
            roots=audit.proof_roots(editor,test,env)
            digest=hashlib.sha256(json.dumps(roots,sort_keys=True).encode()).hexdigest()
            assert digest=='bc4f46e58aa8664d257a2a781ef0803d6a6cfd9f7b0a142ab3ce295af5a224be'
            paths=audit.run('git','ls-tree','-r','--name-only',rev,'editor',cwd=repo).decode().splitlines()
            counts=audit.cost(editor,paths,env)
            binary=hashlib.sha256((editor/'.lake/build/bin/patchelf').read_bytes()).hexdigest()
            assert binary == NATIVE[kind]
            print(kind, binary, counts, len(roots),hashlib.sha256(json.dumps(roots,sort_keys=True).encode()).hexdigest(), flush=True)

if __name__=='__main__':
    repo,evidence,batteries=map(lambda x:Path(x).resolve(),sys.argv[1:4])
    with tempfile.TemporaryDirectory() as work:
        main(repo, Path(work),evidence,batteries,sys.argv[4:] or ['previous','byte','getline','ifstream'])
