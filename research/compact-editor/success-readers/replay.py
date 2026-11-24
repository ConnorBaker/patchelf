"""Check source equality, seven release roots, stopped-row and header-order laws on a patched archive."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[2]
prior = here.parent/'resolution-note/repeat'
row = here.parent/'foreign-path-inventory/terminal-row'
base = '1c88b14c7cec93b97b34cf4491a84e659164c026'
bat = Path.home()/'Packages/mathlib4/.lake/packages/batteries'

def run(args, **kw):
    subprocess.run(args,check=True,**kw)

def original(path):
    return subprocess.check_output(['git','show',base+':'+path],cwd=repo).decode()

def proofs(e,w):
    registry = json.loads((prior/'raw-open-core.json').read_text())
    tool = 'Batteries/Tactic/OpenPrivate'
    (w/tool).parent.mkdir(parents=True)
    (w/(tool+'.lean')).write_bytes(subprocess.check_output(['git','show',registry['batteries']+':'+tool+'.lean'],cwd=bat))
    for name in ('OneInput','Snapshot','Published'):
        shutil.copyfile(prior/(name+'.lean'),w/(name+'.lean'))
    for patch in ('multi-input','clear-nodeflib','one-input'):
        run(['patch','--batch','--fuzz=0','-s','Published.lean',prior/(patch+'.patch')],cwd=w)
    shutil.copyfile(here.parent/'package-options/FlagFile.lean',w/'FlagFile.lean')
    shutil.copyfile(here.parent/'clear-version/ClearedWord.lean',w/'ClearedWord.lean')
    run(['patch','--batch','--fuzz=0','-s','-p1','-i',here.parent/'raw-provider/component-split/file-proofs.patch'],cwd=w)
    for name,digest in registry['proof_sources'].items():
        path=w/(name+'.lean')
        path.write_text(path.read_text().replace('if_true','ite_true').replace('if_false','ite_false'))
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest
    sys.path.insert(0,str(row))
    import replay as terminal
    terminal.materialize(w)
    shutil.copyfile(here.parent/'layout-options/NoSort.lean',w/'NoSort.lean')
    (w/'Audit.lean').write_text('import Published\nimport FlagFile\nimport ClearedWord\nimport Editor.SearchPath.FirstProvider\nimport NoSort\nimport Terminal\n'+''.join(
        '#print axioms '+name+'\n' for name in ('CommandLaw.build_same','CommandLaw.build_deferred','CommandLaw.noDefaultLib_existing',
        'CommandLaw.printBefore','selected_word','FirstProvider.first_shrink','Editor.Dynamic.insertPath_reads','TerminalRow.insert','TerminalRow.atStop','CommandLaw.noSort')))
    env=dict(os.environ,LEAN_PATH=str(w)+os.pathsep+str(e/'.lake/build/lib/lean'))
    for name in (tool,*registry['proof_lines'],'Wire','Terminal','NoSort','Audit'):
        run(['lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],cwd=w,env=env)
    run(['leanchecker','--fresh','Audit'],cwd=w,env=env)

def equalities(e,w):
    path='Editor/Dynamic.lean'
    old=original('editor/'+path)
    s=(e/path).read_text()
    end=s.rindex('\nend Editor.Dynamic')
    evidence=''
    for name,following,args in [('realize','edit','src request pageSize'),('removeChecked','remove','src paths needed')]:
        body=old[old.index('def '+name+' ('):old.index('def '+following+' (',old.index('def '+name+' ('))]
        evidence+=body.replace('def '+name+' (','private def frozen'+name+' (',1)
        evidence+='theorem '+name+'Equiv {'+args+'} : '+name+' '+args+' = frozen'+name+' '+args+' := rfl\n'
    (w/'Equality.lean').write_text(s[:end]+evidence+s[end:])
    env=dict(os.environ,LEAN_PATH=str(w)+os.pathsep+str(e/'.lake/build/lib/lean'))
    run(['lean','-DwarningAsError=true','-o','Equality.olean','Equality.lean'],cwd=w,env=env)
    run(['leanchecker','--fresh','Equality'],cwd=w,env=env)

if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='success-readers-') as tmp:
        w=Path(tmp)
        run(['lean','-DwarningAsError=true',here/'ProjectionWP.lean'],cwd=w)
        if len(sys.argv)>1:
            e=Path(sys.argv[1]).resolve()
        else:
            with tempfile.TemporaryFile() as a:
                run(['git','archive',base,'editor'],cwd=repo,stdout=a)
                a.seek(0)
                run(['tar','-x'],stdin=a,cwd=w)
            run(['patch','--fuzz=0','-s','-p1','-i',here/'proof.patch'],cwd=w)
            e=w/'editor'
            run(['lake','build','patchelf','Editor.DynamicPrefixProof','Editor.SearchPath.FirstProvider'],cwd=e)
        equalities(e,w)
        proofs(e,w)
