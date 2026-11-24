"""Build a complete proof distribution for each stopped-row design, on one ordinary editor."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile

import package

HERE = Path(__file__).resolve().parent
ROOT = Path(subprocess.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
BASE = '17b7f02a6a2aaf53c8f4bc74701d484c5f056f0a'
SHARED = 'd237472b81cb14c265034a935a3cedfb105c6c6d'
NATIVE = 'bd138918868a2fb65d392b8d961834d8ec33048dfd08a23e223560033b8f2036'
ORIGINAL = 'af2cf00d776f02c716ca64ec4b1e9796c33abd159afccb65840133b313c63215'
CUT = 'a72121a1bc7671c138407a4a40d5d18fb71f3b3b32a02e13bc8f1b0600edf7e7'
MODES = dict(stock=[],fold=['fold'],cut=['cut'],focus=['cut','focus'])

def git(*args):
    return subprocess.check_output(['git','-C',ROOT,*args])

def command(*args, cwd, path=None):
    env = os.environ.copy()
    if path: env['LEAN_PATH'] = path
    r = subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if r.returncode: raise RuntimeError(f'{args}\n{r.stdout}')
    return r.stdout

def ledger(src, module, dst):
    many = re.search(r'let roots := \[(.*?)\]\s+for root in roots \+\+ \[(.*?)\]',src,re.S)
    names = re.findall(r'``[\w.]+',many[1]+many[2])
    assert len(set(names)) == len(names) == 33
    dst.write_text(f'import {module}\nopen Lean in\nrun_meta do\n  for root in [{", ".join(names)}] do\n'
                   '    let info ← getConstInfo root\n'
                   '    let digest ← IO.Process.run {cmd := "sha256sum"} (some (toString (repr info.type)))\n'
                   '    IO.println s!"{root} {digest.take 64}"\n')

def run(work, rev, modes):
    with tarfile.open(fileobj=io.BytesIO(git('archive',rev,'editor'))) as ar:
        ar.extractall(work,filter='data')
    editor = work/'editor'
    proofs = editor/'proofs'
    audit = proofs/'Audit.lean'
    old = audit.read_text()
    batteries = ROOT/'editor/proofs/.lake/packages/batteries'
    if batteries.exists():
        assert command('git','rev-parse','HEAD',cwd=batteries).strip()=='4af7237d146261353907b06a01b6f3fc06cfa067'
        (proofs/'.lake/packages').mkdir(parents=True)
        (proofs/'.lake/packages/batteries').symlink_to(batteries)
    command('lake','build','patchelf',cwd=editor)
    exe=editor/'.lake/build/bin/patchelf'
    assert hashlib.sha256(exe.read_bytes()).hexdigest()==NATIVE
    reference = work/'upstream'
    reference.mkdir()
    for name in ['elf.h','patchelf.h','patchelf.cc']:
        (reference/name).write_bytes(git('show','2b4b49d36b62690860414dd127f567be4f1f3208:src/'+name))
    command('c++','-std=c++17','-O0','-D_FILE_OFFSET_BITS=64','patchelf.cc','-o','patchelf',cwd=reference)
    tracked=git('ls-tree','-r','--name-only',rev,'editor').decode().splitlines()
    results={}
    for mode in modes:
        for f in ['editor/Editor/DynamicPrefixProof.lean','editor/Editor/TerminalRow.lean','editor/proofs/Audit.lean']:
            (work/f).write_bytes(git('show',rev+':'+f))
        for patch in MODES[mode]:
            command('patch','-s','-p1','-i',HERE/(patch+'.patch'),cwd=work)
        command('lake','-d','proofs','build',cwd=editor)
        support=work/mode
        support.mkdir()
        path=str(support)+':'+command('lake','-d','proofs','env','printenv','LEAN_PATH',cwd=editor).strip()
        def strict(mod):
            command('lean','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean',cwd=support,path=path)
        if 'cut' not in MODES[mode]:
            command('leanchecker','--fresh','Audit',cwd=support,path=path)
        ledger(audit.read_text(),'Audit',support/'Ledger.lean')
        digest=hashlib.sha256(command('lean','Ledger.lean',cwd=support,path=path).encode()).hexdigest()
        assert digest==(CUT if 'cut' in MODES[mode] else ORIGINAL)
        if 'cut' in MODES[mode]:
            shutil.copyfile(HERE/'Migration.lean',support/'Migration.lean')
            strict('Migration')
            (support/'LegacyAudit.lean').write_text('import Migration\n'+old)
            strict('LegacyAudit')
            ledger(old,'LegacyAudit',support/'LegacyLedger.lean')
            assert hashlib.sha256(command('lean','LegacyLedger.lean',cwd=support,path=path).encode()).hexdigest()==ORIGINAL
            shutil.copyfile(HERE/'Cuts.lean',support/'Cuts.lean')
            strict('Cuts')
            (support/'Case.lean').write_text('import Migration\n'+git('show',rev+':research/compact-editor/debug-source/Case.lean').decode())
            (support/'FlagQualify.lean').write_bytes(git('show',rev+':research/compact-editor/package-options/FlagQualify.lean'))
            if mode=='focus':
                for m in ('FlagMigration','FlagClient'):
                    shutil.copyfile(HERE/(m+'.lean'),support/(m+'.lean'))
                    strict(m)
            (support/'Combined.lean').write_text('import Audit\nimport LegacyAudit\n'+('import FlagClient\n' if mode=='focus' else ''))
            strict('Combined')
            command('leanchecker','--fresh','Combined',cwd=support,path=path)
            fixtures=support/'packages'
            fixtures.mkdir()
            prior=os.environ.get('LEAN_PATH')
            try:
                os.environ['LEAN_PATH']=path
                package.check(exe,fixtures,['lean','--run',support/'FlagQualify.lean'],['lean','--run',support/'Case.lean'],reference/'patchelf')
                observed=command('lean','--run',support/'Cuts.lean',fixtures/'libguest-0.so',fixtures/'libguest-4.so',cwd=support,path=path)
                assert observed.count('no source')==3 and observed.count('source and write; final stop some (0, 133)')==3 and 'cut 6: source and write' in observed
            finally:
                if prior is None: os.environ.pop('LEAN_PATH',None)
                else: os.environ['LEAN_PATH']=prior
        def lines(files):
            return sum(len((work/f).read_bytes().splitlines()) for f in files)
        production=[f for f in tracked if f.endswith('.lean') and not f.startswith(('editor/proofs/','editor/tests/')) and f!='editor/lakefile.lean']
        clients=[f for f in tracked if f.startswith('editor/proofs/') and f.endswith('.lean') and f!='editor/proofs/Audit.lean']
        cost=lines(production)+lines(clients)
        stock={BASE:7098,SHARED:7073}[rev]
        assert cost==stock+{'stock':0,'fold':45,'cut':-26,'focus':3}[mode]
        results[mode]={'registered_lean':cost,'ordinary_lean':4000,'clients':lines(clients),'types':digest}
    print(json.dumps({'distribution':rev,'editor_sha256':NATIVE,'results':results},indent=2))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--distribution',choices=[BASE,SHARED],default=BASE)
    parser.add_argument('modes',nargs='*',default=list(MODES))
    args=parser.parse_args()
    if any(m not in MODES for m in args.modes): parser.error(f'choose among {list(MODES)}')
    with tempfile.TemporaryDirectory(prefix='patchelf-stopped-cut-') as path:
        run(Path(path),args.distribution,args.modes)
