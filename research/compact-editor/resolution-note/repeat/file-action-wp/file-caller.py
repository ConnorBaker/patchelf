"""Replay past revisions in a temporary archive. Invoke with 'local', 'core' or 'wp' and the pinned SDK on PATH."""
from pathlib import Path
import hashlib, io, json, os, re, shutil, subprocess, sys, tarfile, tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path(subprocess.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
REV = '78b0b97facd9d0bc983b895e70ba3f2650751417'
CPP = '2b4b49d36b62690860414dd127f567be4f1f3208'
NATIVE = 'c0cd89c792a3bcf487f6bdab3e6fd0c58be0b665003da4a8d60d67095d7d604a'
BATS = '4af7237d146261353907b06a01b6f3fc06cfa067'

def run(cmd, at, env=None):
    p = subprocess.run(cmd,cwd=at,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if p.returncode:
        raise RuntimeError(str(cmd)+'\n'+p.stdout)
    return p.stdout

def controls(at, binary, reference):
    d=at/'package-options'
    cases=[('flags',d/'client.so',['--no-default-lib']),('clear',d/'libapi.so',['--clear-symbol-version','unused_name'])]
    results=[]
    for actor,command in [('integrated',binary),('reference',reference)]:
        for family,source,request in cases:
            for debug in (False,True):
                target=d/'target';missing=d/'missing-provider-input'
                env={k:v for k,v in os.environ.items() if k!='PATCHELF_DEBUG'}
                if debug:env['PATCHELF_DEBUG']='1'
                for mode in ('normal','locked','missing-first','missing-second'):
                    shutil.copyfile(source,target);os.utime(target,ns=(123456789,123456789))
                    target.chmod(0o444 if mode=='locked' else 0o755)
                    inputs={'normal':[target],'locked':[target],'missing-first':[missing,target],'missing-second':[target,missing]}[mode]
                    p=subprocess.run([command,*request,*inputs],env=env,capture_output=True,text=True)
                    target.chmod(0o755)
                    changed=target.read_bytes()!=source.read_bytes()
                    published=target.stat().st_mtime_ns!=123456789
                    assert (p.returncode==0)==(mode=='normal'),(actor,family,mode,p)
                    assert published==(mode in ('normal','missing-second'))
                    assert changed==(published and family=='flags')
                    if mode.startswith('missing'):assert "getting info about '"+str(missing)+"': No such file or directory" in p.stderr
                    if debug:
                        writes=[line for line in p.stderr.splitlines() if line.startswith('writing ')]
                        assert writes==([] if mode=='missing-first' else ['writing '+str(target)])
                        if mode=='missing-second':assert p.stderr.index('writing '+str(target))<p.stderr.index('getting info')
                    if mode=='locked':assert 'ermission denied' in p.stderr
                    results.append([actor,family,debug,mode,p.returncode,changed,published])
    return results

def bind(at, proof, env):
    previous=subprocess.check_output(['git','-C',ROOT,'show',REV+':editor/proofs/OneInput.lean'],text=True)
    literal=previous[previous.index('def fileAction '):previous.index('def fileErrors ')]
    with (at/'Prior.lean').open('a') as f:
        f.write('open private NameSet fileEdit debugLine from Main\nnamespace CommandLaw\n'+literal.replace('def fileAction ','def historicalFileAction ',1)+
                'theorem unchangedAction : historicalFileAction = fileAction := rfl\nend CommandLaw\n')
    shutil.copyfile(HERE/'FileModeFailure.lean',at/'Failure.lean')
    (at/'Both.lean').write_text('import Audit\nimport Failure\nimport Prior\n#print axioms Prior.noDefaultLib_mode\n#print axioms Prior.clear_fixed_mode\n')
    for name in ['Prior','Failure','Both']:
        print(run(['lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],at,env),end='')
    src=(proof/'Audit.lean').read_text()
    scopes=re.search(r'let roots := \[(.*?)\]\s+for root in roots \+\+ \[(.*?)\]',src,re.S)
    names=re.findall(r'``[\w.]+',scopes[1]+scopes[2])
    assert len(set(names))==len(names)==33
    ledger='import Both\nopen Lean in\nrun_meta do\n  for root in ['+', '.join(names)+'] do\n    let info ← getConstInfo root\n    let digest ← IO.Process.run {cmd := "sha256sum"} (some (toString (repr info.type)))\n    IO.println s!"{root} {digest.take 64}"\n'
    digests=[]
    for historical in (False,True):
        code=ledger
        if historical:
            for name in ('clear_fixed_mode','noDefaultLib_mode'):code=code.replace('CommandLaw.'+name,'Prior.'+name)
        (at/'Ledger.lean').write_text(code)
        results=run(['lean','Ledger.lean'],at,env).replace('Prior.','CommandLaw.')
        digests.append(hashlib.sha256(results.encode()).hexdigest())
        unaffected=''.join(line for line in results.splitlines(keepends=True) if not line.startswith(('CommandLaw.clear_fixed_mode ','CommandLaw.noDefaultLib_mode ')))
        assert hashlib.sha256(unaffected.encode()).hexdigest()=='09d0b0c28c0edb9ee0a346946f686d8a1d75dd9aa5fa474fc0997352952f3759'

    run(['leanchecker','--fresh','Both'],at,env)
    return digests

def check(at, mode):
    archive=subprocess.check_output(['git','-C',ROOT,'archive',REV,'editor'])
    with tarfile.open(fileobj=io.BytesIO(archive)) as tree:tree.extractall(at, filter='data')
    editor=at/'editor';proof=editor/'proofs';b=ROOT/'editor/proofs/.lake/packages/batteries'
    assert run(['git','rev-parse','HEAD'],b).strip()==BATS
    (proof/'.lake/packages').mkdir(parents=True);(proof/'.lake/packages/batteries').symlink_to(b)
    patch = 'local-file-proofs.patch' if mode=='local' else 'file-caller.patch'
    run(['git','apply',HERE/patch],at)
    if mode=='wp':run(['git','apply',HERE/'file-caller-wp.patch'],at)
    run(['lake','build','patchelf'],editor);run(['lake','-d','proofs','build'],editor)
    native=editor/'.lake/build/bin/patchelf'
    assert hashlib.sha256(native.read_bytes()).hexdigest()==NATIVE
    env=dict(os.environ,LEAN_PATH=str(at)+':'+run(['lake','env','printenv','LEAN_PATH'],proof).strip())
    shutil.copyfile(HERE/'FileModePrior.lean',at/'Prior.lean')
    if mode=='local':
        run(['leanchecker','--fresh','Audit'],at,env)
        types=None
    else:
        types=bind(at,proof,env)
    sys.path.insert(0,str(editor/'tests'))
    import comparison, package_options
    for f in ['patchelf.cc','patchelf.h','elf.h']:(at/f).write_bytes(subprocess.check_output(['git','-C',ROOT,'show',CPP+':src/'+f]))
    reference=at/'reference'
    run(['c++','-std=c++17','-O0','-D_FILE_OFFSET_BITS=64','patchelf.cc','-o',reference],at)
    package_options.check(reference,native,at,comparison.library,comparison.sections,comparison.run)
    labels=run(['lean','--run',HERE.parents[2]/'package-options/FlagQualify.lean',at/'package-options/client.so'],at,env)
    assert 'Except.ok' in labels
    (at/'Clear.lean').write_text('''import Editor.SymbolVersion
open Editor
def main (args : List String) : IO Unit := do
  let [f] := args | throw (IO.userError "path")
  let (_,rs) ← IO.ofExcept (SymbolVersion.named (← IO.FS.readBinFile f))
  unless SymbolVersion.cleared rs ["unused_name".toUTF8] == rs do throw (IO.userError "changed")
  IO.println s!"{rs.size} original version rows fixed"
''')
    clear=run(['lean','--run','Clear.lean',at/'package-options/libapi.so'],at,env).strip()
    clientlines=sum(len(p.read_bytes().splitlines()) for p in proof.glob('*.lean') if p.stem not in ('lakefile','Audit'))
    print(json.dumps(dict(mode=mode,source=REV,native=NATIVE,clients=clientlines,types=types,full=4767+clientlines,
                          flags=labels.strip(),clear=clear,states=controls(at,native,reference)),indent=2))

if __name__=='__main__':
    [mode]=sys.argv[1:]
    assert mode in ('local','core','wp') and os.geteuid()!=0
    with tempfile.TemporaryDirectory(prefix='patchelf-file-caller-') as tmp:check(Path(tmp),mode)
