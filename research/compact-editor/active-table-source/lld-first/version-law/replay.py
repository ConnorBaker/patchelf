"""Cold-check the original bindings, conditional version-query extension and package observations."""
from pathlib import Path
import hashlib
import io
import json
import os
import runpy
import shutil
import subprocess
import tarfile
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[4]
pin = '392703b1941fe471ac03553830d08214620cf00a'
native = '8f953a16ce69bd3df72ed6ca3548ea6b03f6968565775646e40729de64ce07ed'


def main(stage):
    def run(*args, cwd=stage, env=None):
        subprocess.run(args, cwd=cwd, env=env, check=True)
    editor = stage/'editor'
    archive = subprocess.check_output(['git','-C',repo,'archive',pin,'editor'])
    with tarfile.open(fileobj=io.BytesIO(archive)) as files:
        files.extractall(stage,filter='data')
    source = (editor/'Editor/Versions.lean').read_text()
    body = source[source.index('def chain '):source.index('def words ')]
    for old,new in [('chain','formerChain'),('layout','formerLayout'),('sites','formerSites'),('wordQuery','formerWordQuery')]:
        body = body.replace(old,new)
    (stage/'Former.lean').write_text('import Editor.Versions\nopen Acquisition\nnamespace Editor.Versions\n'+body+'end Editor.Versions\n')
    env = os.environ | {'LEAN_PATH':str(stage)+':'+str(editor/'.lake/build/lib/lean')}
    run('lake','build','+Editor.Versions',cwd=editor)
    run('lean','-DwarningAsError=true','-o','Former.olean','Former.lean',env=env)
    (stage/'Source.lean').write_text('import Former\nopen Editor.Versions\n' +
        'theorem source_layout : @formerLayout = @layout := rfl\n' +
        'theorem source_words : @formerWordQuery = @wordQuery := rfl\n')
    run('lean','-DwarningAsError=true','-o','Source.olean','Source.lean',env=env)
    run('leanchecker','--fresh','Source',env=env)
    run('git','apply',here/'legacy.patch')
    run('lake','build','patchelf',cwd=editor)
    binary = editor/'.lake/build/bin/patchelf'
    assert hashlib.sha256(binary.read_bytes()).hexdigest() == native
    proofs = editor/'proofs'
    battery = proofs/'.lake/packages/batteries'
    battery.parent.mkdir(parents=True)
    run('git','clone','-q','--shared',repo/'editor/proofs/.lake/packages/batteries',battery)
    run('git','-C',battery,'checkout','-q','--detach',json.loads((proofs/'lake-manifest.json').read_text())['packages'][0]['rev'])
    run('lake','build','Audit',cwd=proofs)
    env['LEAN_PATH'] = str(stage)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=proofs,text=True).strip()
    for mod in ('Former','Inclusion','VersionQueryInclusion'):
        if mod != 'Former':
            shutil.copyfile(here/(mod+'.lean'),stage/(mod+'.lean'))
        run('lean','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean',env=env)
    (stage/'Joined.lean').write_text('import Audit\nimport VersionQueryInclusion\n')
    run('lean','-DwarningAsError=true','-o','Joined.olean','Joined.lean',env=env)
    run('leanchecker','--fresh','Joined',env=env)
    shutil.copyfile(here/'Cases.lean',stage/'Cases.lean')
    run('lean','-DwarningAsError=true','Cases.lean',env=env)
    work = stage/'version-sections'
    work.mkdir()
    cases = runpy.run_path(str(here.parent/'version-count/cases.py'))
    sections = cases['check'](binary,work,candidate_digest=native)
    assert sections == json.loads((here/'sections.json').read_text())
    package = stage/'relocated-package'
    package.mkdir()
    clients = runpy.run_path(str(here.parent/'package/moved.py'))
    clients['build'](package)
    def subject(contract, variant):
        return clients['package'](package,binary,'candidate',contract,variant)
    for contract in ('versioned','unversioned'):
        changed = subject(contract,'existing')
        assert changed['edit']['status'] == 0
        if contract == 'versioned':
            assert changed['edit']['file'] == sections['packed-N']['new']
        assert changed['moved_stdout'] == '42 79' and changed['withdrawn_status'] == 127
        assert changed['wrong_version_status'] == int(contract == 'versioned')
        assert subject(contract,'absent')['edit']['diagnostic'] == 'patchelf: no suitable startup DYNAMIC mapping'

if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='patchelf-version-inclusion-proof-') as tmp:
        main(Path(tmp))
