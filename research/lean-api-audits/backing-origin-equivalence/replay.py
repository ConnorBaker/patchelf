"""Verify both historical and successor bindings in separate Lean import worlds."""
from pathlib import Path
import argparse
import os
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for key in ('lean', 'old', 'new', 'out'):
    parser.add_argument('--' + key, type=Path, required=True)
args = parser.parse_args()
source = Path(__file__).resolve().parent
output = args.out.resolve()
output.mkdir(parents=True, exist_ok=False)
for phase, project, tree, modules in (
    ('old', args.old, 'f4e9d45833c0fdb0d78039a42c92581460513408', ['Backing754', 'Original']),
    ('new', args.new, 'b1422aad83a27ee523600df54b877c617955ee79', ['Backing754', 'Eq', 'Audit'])):
    project = project.resolve()
    assert subprocess.check_output(['git','-C',project,'rev-parse','HEAD:lean'],text=True).strip() == tree
    path = project/'Patchelf/Elf/ClassPlacement.lean'
    body = path.read_text()
    if phase == 'old':
        old = body[body.index('def View.backingWith'):body.index('\ndef View.backing (')]
        assert old.replace('View.backingWith','View.backingWith754',1) in (source/'Backing754.lean').read_text()
    path = output/phase
    path.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,(path,project/'.lake/build/lib/lean'))))
    for module in modules:
        shutil.copyfile(source/(module+'.lean'),path/(module+'.lean'))
        subprocess.run([args.lean.resolve(), '-DwarningAsError=true','-o',module+'.olean',module+'.lean'],
                       cwd=path,env=env,check=True)
    if phase == 'new':
        text = subprocess.check_output([args.lean.resolve(),'-DwarningAsError=true','--run',
            source/'OriginCases.lean'],env=env,text=True)
        assert text == (source/'cases.txt').read_text()
        print(text,end='')
