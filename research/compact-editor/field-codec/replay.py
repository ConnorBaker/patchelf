"""Build from pinned source, check the laws, compare ordinary commands, and release all builds."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
import tempfile

from benchmark import bench
from clients import clients

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
BASE = '343ab7525ae4e05c354c9dad8a819dca71ad8f64'
MATH = '5e932f97dd25535344f80f9dd8da3aab83df0fe6'

def run(args, cwd, **kwargs):
    return subprocess.run(args, cwd=cwd, check=True, **kwargs)

def clone(path, target, rev, url=None):
    run(['git','clone','-q','--shared','--no-checkout',path,target], target.parent)
    if url and subprocess.run(['git','cat-file','-e',rev],cwd=target, capture_output=True).returncode:
        run(['git','fetch','-q',url,rev],target)
    run(['git','checkout','-q',rev],target)
    if url:
        run(['git','remote','set-url','origin',url],target)

def cost(root):
    seen = set()
    todo = [root/'Main.lean']
    while todo:
        src = todo.pop()
        if src in seen:
            continue
        seen.add(src)
        for module in re.findall(r'^import (Editor\.[\w.]+)',src.read_text(),re.M):
            todo.append(root.joinpath(*module.split('.')).with_suffix('.lean'))
    def lines(path): return len(path.read_text().splitlines())
    return {'main_files':len(seen),'main_lines':sum(map(lines,seen)),
            'dynamic_proof':lines(root/'Editor/DynamicPrefixProof.lean'),
            'c_adapter':lines(root/'Editor/output.c'),'lakefile':lines(root/'lakefile.lean')}

def replay(args, root):
    os.environ['MATHLIB_CACHE_DIR'] = str(root/'cache')
    os.environ['MATHLIB_NO_CACHE_ON_UPDATE'] = '1'
    math = root/'mathlib'
    clone(args.mathlib,math,MATH,'https://github.com/leanprover-community/mathlib4')
    packages = math/'.lake/packages'
    packages.mkdir(parents=True)
    for p in json.loads((math/'lake-manifest.json').read_text())['packages']:
        clone(args.mathlib/'.lake/packages'/p['name'],packages/p['name'],p['rev'],p['url'])
    run(['lake','exe','cache','get','Mathlib/Data/Nat/Digits/Lemmas.lean'],math)
    with tempfile.TemporaryFile() as archive:
        run(['git','archive',BASE,'editor'],REPO,stdout=archive)
        archive.seek(0)
        run(['tar','-x'],root,stdin=archive)
    source = root/'editor'
    trees = [root/k for k in ['original','core','direct']]
    source.rename(trees[0])
    for i, patch in enumerate(['core.patch','direct.patch'],1):
        shutil.copytree(trees[i-1],trees[i])
        with (HERE/patch).open('rb') as f:
            run(['patch','-p1'],trees[i],stdin=f)
    (trees[2]/'.lake').mkdir()
    (trees[2]/'.lake/packages').symlink_to(packages, target_is_directory=True)
    run(['lake','update','mathlib'],trees[2])
    matrix = []
    seconds = []
    client_lines = []
    mp = run(['lake','env','printenv','LEAN_PATH'],math,capture_output=True,text=True).stdout.strip()
    for tree in trees:
        started = time.perf_counter()
        run(['lake','build','patchelf','Editor.DynamicPrefixProof'],tree)
        seconds.append(round(time.perf_counter()-started,3))
        client_lines.append(clients(REPO,BASE,tree,mp,tree != trees[0],HERE))
        matrix.append(run(['lake','env','lean','--run',HERE/'Cases.lean'],tree,capture_output=True).stdout)
    assert matrix[0] == matrix[1] == matrix[2]
    assert len(matrix[0].splitlines()) == 696
    run(['lean',HERE/'Bridge.lean'],trees[1],env=dict(os.environ,LEAN_PATH=f"{trees[1]}/.lake/build/lib/lean:{mp}"))
    result = bench([tree/'.lake/build/bin/patchelf' for tree in trees],args.libc)
    result.update(cold_lake_build_seconds=seconds,proof_client_lines=client_lines,source_costs=[cost(tree) for tree in trees],case_sha256=hashlib.sha256(matrix[0]).hexdigest())
    print(json.dumps(result,indent=2))

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib',type=Path,default=Path.home()/'Packages/mathlib4')
    parser.add_argument('--libc',type=Path,required=True)
    args = parser.parse_args()
    assert 'version 4.29.1' in subprocess.check_output(['lean','--version'],text=True)
    with tempfile.TemporaryDirectory(prefix='field-codec-replay-') as tmp:
        replay(args,Path(tmp))
