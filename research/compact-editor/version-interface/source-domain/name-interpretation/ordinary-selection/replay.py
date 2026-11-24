"""Compare the full ordinary/registered graph, original resource theorem, and GNU package edits."""
from importlib import metadata
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import os
import runpy
import shutil
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p/'editor/proofs/Slot.lean').is_file())
REV = 'fd0e939c8d4937ed62097594a6cff262b8187935'
NATIVE = '611caa82436cb774ef2fdab93abddf94b47285130448035c612f29ce9654665d'
NEW_NATIVE = '7eadbf62eca679d730b1dfedc3d656f5be60143315d2ad6fc89b82eff3f8d515'
BATTERIES = '4af7237d146261353907b06a01b6f3fc06cfa067'
MEASURE = runpy.run_path(str(ROOT/'research/compact-editor/debug-source/stopped-view/source-projection/replay.py'))
run = MEASURE['run']
DOMAIN = HERE.parents[1]


def report_files(work):
    digest = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
    for folder in sorted((work/'packages').iterdir()):
        argv = (folder/'args').read_text().splitlines()[:-1]
        print(folder.name,json.dumps(argv),*(digest(folder/f) for f in ('original.so','mid.so','seq.so')))
    for line in (work/'fitting/set-inputs').read_text().splitlines():
        label,src,req,out = line.split('\t')
        print(label,json.dumps(req),digest(Path(src)),digest(Path(out)) if out != '-' else 'refused')


def compare(work):
    assert '4.36.0-rc2' in run('lean','--version').decode()
    assert metadata.version('auditwheel') == '6.8.2'
    archive = work/'frozen.tar'
    run('git','archive',REV,'editor','-o',archive,cwd=ROOT)
    with tarfile.open(archive) as f: f.extractall(work,filter='data')
    archive.unlink()
    editor = work/'editor'
    tests = work/'test'
    tests.mkdir()
    dep = editor/'proofs/.lake/packages/batteries'
    dep.parent.mkdir(parents=True)
    local = ROOT/'editor/proofs/.lake/packages/batteries'
    assert run('git','rev-parse','HEAD',cwd=local).decode().strip() == BATTERIES
    run('git','clone','-q','--shared',local,dep)
    run('git','checkout','-q',BATTERIES,cwd=dep)
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[tests,editor/'proofs/.lake/build/lib/lean',
        editor/'.lake/build/lib/lean',dep/'.lake/build/lib/lean'])))
    paths = set(run('git','ls-tree','-r','--name-only',REV,'editor',cwd=ROOT).decode().splitlines())
    exe = editor/'.lake/build/bin/patchelf'
    proof = editor/'proofs/FileRealization.lean'
    original_proof = proof.read_bytes()
    source = editor/'Editor/Dynamic.lean'
    original_source = source.read_text()
    def delta(file):
        run('patch','--batch','-p1','-i',HERE/(file+'.patch'),cwd=work)
    def build(label,hash_):
        run('lake','build','patchelf',cwd=editor)
        run('lake','-d','proofs','build',cwd=editor)
        assert hashlib.sha256(exe.read_bytes()).hexdigest() == hash_
        sizes = MEASURE['cost'](editor,paths,env)
        print(label,sizes,sum(sizes),hash_)
        return MEASURE['proof_roots'](editor,tests,env),sum(sizes)
    old,total = build('original',NATIVE)
    assert total == 7071
    old_exe = work/'original'
    shutil.copy2(exe,old_exe)
    delta('control')
    roots,total = build('only-substitute',NATIVE)
    assert (roots,total) == (old,7066)
    proof.write_bytes(original_proof)
    delta('shared')
    roots,total = build('shared-selection',NEW_NATIVE)
    assert (roots,total) == (old,7056)
    delta('source-reads')
    roots,total = build('shared-resident-reads',NEW_NATIVE)
    assert (roots,total) == (old,7066)
    print('Every one of the 33 type fingerprints matches in all four graphs.')
    check = dict(cwd=tests,env=env)
    for module in ['Audit','ForceStage','FileRealization','WheelStage','SourceFile','Slot','WheelFile']:
        run('leanchecker','--fresh',module,**check)
    print('Fresh kernel accepted product clients.')
    # Compile the literal baseline implementation and new implementation under the same module.
    eq = work/'equality/Editor'
    eq.mkdir(parents=True)
    prior = original_source[original_source.index('def realize (src '):original_source.index('def edit (src ',original_source.index('def realize (src '))]
    first = source.read_text().rsplit('end Editor.Dynamic',1)[0]
    tail = (HERE/'Equivalent.lean.txt').read_text()
    (eq/'Dynamic.lean').write_text(first+'\n'+prior.replace('def realize (src ','private def previous (src ',1)+tail+'end Editor.Dynamic\n')
    log = run('lean','-DmaxHeartbeats=200000','-o','Editor/Dynamic.olean','Editor/Dynamic.lean',cwd=eq.parent,env=env)
    assert b"'Editor.Dynamic.allNameInputs' depends on axioms: [propext, Classical.choice, Quot.sound]" in log
    print(log.decode().strip())
    migration = (HERE/'Migration.lean').read_text()
    historical = run('git','show',REV+':editor/proofs/ForceStage.lean',cwd=ROOT).decode()
    required = historical[historical.index('namespace FitPath'):historical.index('def select')].replace('namespace FitPath','namespace Previous')
    assert required in migration
    (tests/'Migration.lean').write_text(migration+'\n#print axioms previousSelection\n#print axioms Previous.Stage.updated\n')
    print(run('lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o','Migration.olean','Migration.lean',**check).decode().strip())
    run('leanchecker','--fresh','Migration',**check)
    (tests/'ResidentChoice.lean').write_text((HERE/'ResidentChoice.lean').read_text()+'\n#print axioms residentChoice\n')
    print(run('lean','-DwarningAsError=true','-DmaxHeartbeats=200000',tests/'ResidentChoice.lean',**check).decode().strip())
    run(sys.executable,'-B',DOMAIN/'forced-stage/prepare.py',work/'packages',old_exe,cwd=work)
    data = sorted((work/'packages').iterdir())
    run(sys.executable,'-B',ROOT/'research/compact-editor/raw-provider/nix-fixup/multiple/set_cases.py',work/'fitting',old_exe,cwd=work)
    # Capture the literal before/after files, including paths that the linker embedded in the inputs.
    report_files(work)
    print(run(sys.executable,"-B",HERE/"watched.py",work/"fitting",cwd=work).decode().strip())
    def probe(source,expr):
        dest = tests/source.name
        dest.write_text(source.read_text()+'\n#eval '+expr+'\n')
        print(run('lean','-DwarningAsError=true','-DmaxHeartbeats=200000',dest,**check).decode().strip())
    folders = json.dumps(list(map(str,data)))
    probe(DOMAIN/'forced-stage/Probe.lean',folders+'.forM checkWheel')
    probe(HERE/'Prediction.lean',folders+'.forM compareSource')
    probe(HERE/'FittingProbe.lean','checkFitting '+json.dumps(str(work/'fitting/set-inputs')))
    outcome = run(sys.executable,'-B',HERE.parent/'families.py',editor,old_exe,work/'packages',work/'fitting/set-inputs',cwd=work)
    facts = json.loads(outcome)
    assert sum(facts['matched'].values()) == 42
    print(outcome.decode().strip())


if __name__ == '__main__':
    with TemporaryDirectory(prefix='patchelf-shared-selection-') as temp:
        compare(Path(temp))
