"""Rebuild the 10298194e source implication and its optional old/new comparator."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path(subprocess.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
REV = '10298194e'
HIST = 'research/compact-editor/armhf-interpreter-prefix/'
RUNTIME = ['Editor.Header','Editor.StringPool','Editor.Section','Editor.Versions','Editor.Dynamic',
           'Editor.Interpreter','Editor.Stack','Editor.SearchPath','Editor.Output','Main']
PROOF = ['Projection','Installed','Placement','Payload','CheckedGroup']


def blob(path):
    return subprocess.check_output(['git','-C',ROOT,'show',f'{REV}:{path}'])


def compile_at(work, sdk, leaf, kernel=False):
    src = leaf.replace('.','/')+'.lean'
    prefix = {'LEAN_PATH':str(work),'PATH':str(sdk)+os.pathsep+os.defpath,'HOME':str(Path.home())}
    if kernel:
        cmd = [sdk/'leanchecker','--fresh',leaf]
    else:
        cmd = [sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',src[:-5]+'.olean',src]
    subprocess.run(cmd,cwd=work,env=prefix,check=True)


def graph(work, leaves, sdk):
    rows = {}
    for leaf in leaves:
        source = work/(leaf.replace('.','/')+'.lean')
        paths = subprocess.check_output([sdk/'lean','--deps',source],cwd=work,
            env={**os.environ,'LEAN_PATH':str(work)},text=True).splitlines()
        direct = {p for p in map(Path,paths) if p.is_relative_to(work)}
        rows[leaf] = {'lines':len(source.read_bytes().splitlines()),
                      'hash':hashlib.sha256(source.read_bytes()).hexdigest(),
                      'imports':sorted(str(p.relative_to(work)).removesuffix('.olean').replace('/','.') for p in direct)}
    return rows


def main(tmp, sdk, measure):
    normal = tmp/'product'
    normal.mkdir()
    (normal/'Editor').mkdir()
    for leaf in RUNTIME:
        rel = leaf.replace('.','/')+'.lean'
        (normal/rel).write_bytes(blob('editor/'+rel))
    old = (normal/'Editor/Dynamic.lean').read_text()
    old_graph = graph(normal,RUNTIME,sdk)
    subprocess.run(['patch','-p1','-i',HERE/'factor.patch'],cwd=normal,check=True,
                   stdout=subprocess.DEVNULL)
    new = (normal/'Editor/Dynamic.lean').read_text()
    for leaf in ['Placement','Payload','CheckedGroup','Case','Audit','FrozenAudit']:
        shutil.copyfile(HERE/(leaf+'.lean'),normal/(leaf+'.lean'))
    proj = blob(HIST+'projected/Projection.lean').decode()
    (normal/'Projection.lean').write_text(proj.replace('import Editor.Interpreter','import Editor.Header',1))
    pool = blob(HIST+'pool-names/PoolFile.lean').decode().split('/-- Elect the resulting named')[0]
    (normal/'Installed.lean').write_text(pool+'end WindowFile\n')
    for leaf in RUNTIME+PROOF+['Audit']:
        compile_at(normal,sdk,leaf)
    compile_at(normal,sdk,'CheckedGroup',True)
    data = graph(normal,RUNTIME+PROOF,sdk)
    if measure:
        measure.write_text(json.dumps({'original':old_graph,'factored_and_source_proof':data},indent=2)+'\n')
    else:
        assert json.loads((HERE/'bindings.json').read_text()) == {'original':old_graph,'factored_and_source_proof':data}
    # Test-only visibility of the existing private owners helper, after measuring ordinary sources.
    ip = normal/'Editor/Interpreter.lean'
    ip.write_bytes(ip.read_bytes()+(HERE/'argument.suffix').read_bytes())
    compile_at(normal,sdk,'Editor.Interpreter')
    original = blob('tests/no-rpath-prebuild/no-rpath-i386')
    (tmp/'original').write_bytes(original)
    source = runpy.run_path(str(HERE.parent/'page-alias/replay.py'))['source']
    fixtures = [tmp/'original']
    for lane in range(3):
        for watched in [False,True]:
            f = tmp/f'byte{lane}-{watched}'
            f.write_bytes(source(original,0x804901c+lane,watched))
            fixtures.append(f)
    output = subprocess.check_output([sdk/'lean','--run','Case.lean',*fixtures],cwd=normal,
                                     env={**os.environ,'LEAN_PATH':str(normal)},text=True)
    assert output == (HERE/'cases.log').read_text(), output
    print(output,end='')
    # A separate migration comparator uses the literal historical body obtained above.
    # The factored ordinary CLI and the certificate were already checked without that duplicate.
    a,b = old.index('def freshPlace ('),old.index('\nprivate def Image.placementReads')
    legacy = old[a:b].replace('def freshPlace (','def frozenPlace (',1)
    pos = new.index('\nprivate def Image.placementReads')
    (normal/'Editor/Dynamic.lean').write_text(new[:pos]+'\n'+legacy+'\n\n'+
                                               (HERE/'equivalence.suffix').read_text()+new[pos:])
    for leaf in ['Editor.Dynamic','Placement','Payload','CheckedGroup','FrozenAudit']:
        compile_at(normal,sdk,leaf)
    compile_at(normal,sdk,'CheckedGroup',True)
    print('All checks passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sdk',type=Path,help='the Lean 4.29.1 bin directory')
    parser.add_argument('--bindings',type=Path,help='write source and actual compiler graph')
    options = parser.parse_args()
    sys.dont_write_bytecode = True
    with tempfile.TemporaryDirectory(prefix='compact-i386-source-layout-') as scratch:
        main(Path(scratch),options.sdk.resolve(),options.bindings)
