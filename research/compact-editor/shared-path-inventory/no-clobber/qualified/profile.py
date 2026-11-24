"""Rebuild the pinned proof clients on this specific qualified command."""
from pathlib import Path
import os, runpy, shutil, subprocess

def audit(root, lib, work, bat, identity):
    compact=root/'research/compact-editor'
    repeat=compact/'resolution-note/repeat'
    release=runpy.run_path(str(repeat/'replay.py'))['read_release']('named-path-cache')
    def run(args):subprocess.run(args,cwd=work,env=env,check=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,lib])))
    def patch(target, path):run(['patch','--batch','--fuzz=0','-s',target,'-i',path])
    clients=['OneInput','Snapshot','Published','FlagFile','ClearedWord',*release['additional_proofs']]
    for name in clients[:3]:
        shutil.copyfile(repeat/(name+'.lean'),work/(name+'.lean'))
    for name in ['multi-input','clear-nodeflib','one-input']:
        patch('Published.lean',repeat/(name+'.patch'))
    for name,src in [('FlagFile','package-options'),('ClearedWord','clear-version')]:
        shutil.copyfile(compact/src/(name+'.lean'),work/(name+'.lean'))
    patch('-p1',compact/'raw-provider/component-split/file-proofs.patch')
    for name in clients[:5]:
        p=work/(name+'.lean')
        p.write_text(p.read_text().replace('if_true','ite_true').replace('if_false','ite_false'))
    for item in release['client_patches']:patch('-p0',repeat/item)
    for name,source in release['additional_proofs'].items():shutil.copyfile(repeat/source,work/(name+'.lean'))
    for item in release['final_client_patches']:patch('-p0',repeat/item)
    checked=runpy.run_path(str(repeat/'replay.py'))['checked']
    for name in clients:checked(work/(name+'.lean'),release['proof_sources'][name])
    p=work/'OneInput.lean'
    assert p.read_text().count('Command.mk file.toArray')==1
    p.write_text(p.read_text().replace('Command.mk file.toArray','Command.mk false file.toArray'))
    tools=['Batteries/Tactic/OpenPrivate',*release['proof_tools']]
    for name in tools:
        p=work/(name+'.lean');p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(subprocess.check_output(['git','show',release['batteries']+':'+name+'.lean'],cwd=bat))
    imports=['Published','FlagFile','ClearedWord','Editor.SearchPath.FirstProvider',*release['audit_imports']]
    roots=['CommandLaw.build_same','CommandLaw.build_deferred','CommandLaw.noDefaultLib_existing',
           'CommandLaw.printBefore','selected_word','FirstProvider.first_shrink',*release['additional_roots']]
    if identity:
        shutil.copyfile(identity,work/'Identity.lean');clients+=['Identity'];imports+=['Identity'];roots+=['Qualified.identicalFile']
    (work/'Audit.lean').write_text(''.join('import '+m+'\n' for m in imports)+''.join('#print axioms '+s+'\n' for s in roots))
    for name in [*tools,*clients]:
        print('checking',name,flush=True)
        run(['lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean'])
    report=subprocess.check_output(['lean','-DwarningAsError=true','-o','Audit.olean','Audit.lean'],cwd=work,env=env,text=True)
    expected=[f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in roots]
    assert report.splitlines()==expected
    print(report,end='',flush=True)
    run(['leanchecker','--fresh','Audit'])
