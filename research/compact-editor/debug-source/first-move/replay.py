"""Rebuild the ordinary editor plus its registered and original-domain proof graphs."""
import argparse
import hashlib
import io
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
CUT = HERE.parent/'stopped-view/source-cut'
ROOT = Path(subprocess.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
REV = 'a4d63af4339ca7c957d87c270c9964f266a4b0d9'
FULL = 'f7763fd31721a74a294615d9f3f6bb98454c3d1c'
SOURCE = '2b4b49d36b62690860414dd127f567be4f1f3208'
sys.path.insert(0,str(CUT))
from importlib.util import spec_from_file_location, module_from_spec

def load(name,path):
    spec=spec_from_file_location(name,path)
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

cut = load('cut_replay', CUT/'replay.py')

def sha(b):
    return hashlib.sha256(b).hexdigest()

def git(*args):
    return subprocess.check_output(['git','-C',ROOT,*args])

def cmd(*args,cwd,env=None):
    p=subprocess.run(args,cwd=cwd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode: raise RuntimeError(f'{args}\n{p.stdout}')
    return p.stdout

def build(work,joined,full=False):
    with tarfile.open(fileobj=io.BytesIO(git('archive',FULL if full else REV,'editor'))) as ar: ar.extractall(work,filter='data')
    editor=work/'editor'
    proofs=editor/'proofs'
    if not full:
        if joined: cmd('git','apply',CUT/'cut.patch',cwd=work)
        args=['--exclude=editor/Editor/DynamicPrefixProof.lean'] if joined else []
        cmd('git','apply',*args,HERE/'debug.patch',cwd=work)
        if joined: cmd('git','apply',HERE/'cut-room.patch',cwd=work)
        cmd('git','apply',HERE/'startup-mode.patch',cwd=work)
    battery=ROOT/'editor/proofs/.lake/packages/batteries'
    if battery.is_dir():
        assert cmd('git','rev-parse','HEAD',cwd=battery).strip()=='4af7237d146261353907b06a01b6f3fc06cfa067'
        (proofs/'.lake/packages').mkdir(parents=True)
        (proofs/'.lake/packages/batteries').symlink_to(battery)
    print(cmd('lake','build','patchelf',cwd=editor).strip().splitlines()[-1],flush=True)
    print(cmd('lake','-d','proofs','build',cwd=editor).strip().splitlines()[-1],flush=True)
    return editor

def check(editor,stage,joined,full=False):
    exe=editor/'.lake/build/bin/patchelf'
    print('native',sha(exe.read_bytes()),flush=True)
    proofs=editor/'proofs'
    env=dict(os.environ,LEAN_PATH=str(stage)+':'+cmd('lake','-d','proofs','env','printenv','LEAN_PATH',cwd=editor).strip())
    def strict(m):
        return cmd('lean','-DwarningAsError=true','-o',m+'.olean',m+'.lean',cwd=stage,env=env)
    for m in ['FirstDebug','Previous','Projection','Verify']:
        shutil.copyfile(HERE/(m+'.lean'),stage/(m+'.lean'))
        strict(m)
    text=git('show',REV+':editor/Editor/Dynamic.lean').decode()
    vintage=text[text.index('def checkedDebug '):text.index('theorem debug_present ')]
    (stage/'Original.lean').write_text('import Previous\nopen Editor Header Dynamic\nnamespace Original\nprivate abbrev E := Except String\n'+
        vintage+'theorem previous (src) : addDebug src = FirstNumeric.previous src := rfl\nend Original\n')
    strict('Original')
    imports='import Audit\nimport Projection\nimport Original\n'
    old=git('show',REV+':editor/proofs/Audit.lean').decode()
    if joined:
        shutil.copyfile(CUT/'Migration.lean',stage/'Migration.lean')
        strict('Migration')
        (stage/'LegacyAudit.lean').write_text('import Migration\n'+old)
        strict('LegacyAudit')
        imports+='import LegacyAudit\n'
    (stage/'Both.lean').write_text(imports+'#print axioms FirstNumeric.prependedBody\n#print axioms FirstNumeric.appendedWindow\n#print axioms FirstNumeric.projected\n#print axioms FirstNumeric.prior\n')
    print(strict('Both'),flush=True)
    cmd('leanchecker','--fresh','Both',cwd=stage,env=env)
    for src,mod,expected in [((proofs/'Audit.lean').read_text(),'Audit',cut.CUT if joined else cut.ORIGINAL),
                             (old,'LegacyAudit' if joined else 'Audit',cut.ORIGINAL)]:
        cut.ledger(src,mod,stage/'Ledger.lean')
        digest=sha(cmd('lean','Ledger.lean',cwd=stage,env=env).encode())
        assert digest==expected,(digest,expected)
        print(mod,'33 type digests',digest,flush=True)
    files=[f for f in git('ls-tree','-r','--name-only',REV,'editor').decode().splitlines() if f.endswith('.lean') and
        f not in ('editor/lakefile.lean','editor/proofs/Audit.lean') and not f.startswith('editor/tests/')]
    total=sum(len((editor.parent/f).read_bytes().splitlines()) for f in files)
    assert total==(7071 if full else 7018 if joined else 7044)
    print('reachable maintained Lean',total,flush=True)
    return env

def prepare(work,editor):
    base=work/'before'
    (work/'baseline').mkdir()
    with tarfile.open(fileobj=io.BytesIO(git('archive',REV,'editor'))) as ar: ar.extractall(work/'baseline',filter='data')
    stock=work/'baseline/editor'
    cmd('lake','build','patchelf',cwd=stock)
    shutil.copy(stock/'.lake/build/bin/patchelf',base)
    ref=work/'ref'
    ref.mkdir()
    for f in ['elf.h','patchelf.h','patchelf.cc']: (ref/f).write_bytes(git('show',SOURCE+':src/'+f))
    cmd('c++','-std=c++17','-D_FILE_OFFSET_BITS=64','-O0','patchelf.cc','-o','patchelf',cwd=ref)
    return ref/'patchelf',base

def run():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--standalone',action='store_true')
    parser.add_argument('--distribution',action='store_true',help='use the integrated corrected product source')
    options=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-debug-direct-') as tmp:
        work=Path(tmp)
        joined=not options.standalone
        if options.distribution and not joined: parser.error('distribution contains the shared cut')
        editor=build(work,joined,options.distribution)
        stage=work/'law';stage.mkdir()
        env=check(editor,stage,joined,options.distribution)
        reference,old=prepare(work,editor)
        args=(reference,old,editor/'.lake/build/bin/patchelf')
        for script,extra in [('packages.py',[editor/'tests']),('protection.py',[]),('interactions.py',[editor/'tests',stage])]:
            print(cmd(sys.executable,HERE/script,*extra,*args,cwd=work,env=env),flush=True)

if __name__=='__main__':run()
