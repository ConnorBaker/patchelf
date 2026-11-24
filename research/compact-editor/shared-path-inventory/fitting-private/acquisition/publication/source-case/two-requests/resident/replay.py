"""Replay the two public operations together with the authenticated selected release."""
import argparse,json,os,runpy,shutil,subprocess,sys,tempfile
from pathlib import Path
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
repo=next(p for p in here.parents if (p/'editor/proofs').is_dir())
release_dir=repo/'research/compact-editor/resolution-note/repeat'
from build import make,values
from data import quote

def replay(w, editor, direct, kernel):
    manifest=json.loads((release_dir/'direct-named-set.json').read_text())
    verify=runpy.run_path(str(release_dir/'direct_release.py'))
    assert subprocess.check_output(['lean','--version'],text=True).strip()==manifest['sdk']
    for key,obs in verify['measurements'](editor,manifest['distribution']).items():
        assert manifest[key]==obs,(key,obs)
    run=lambda cmd:subprocess.run(cmd,cwd=w,env=env,check=True)
    lib=editor/'.lake/build/lib/lean'; old=editor/'proofs'; prooflib=old/'.lake/build/lib/lean'
    tools=old/'.lake/packages/batteries/.lake/build/lib/lean'
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[w,prooflib,lib,tools])))
    make(w,editor/'.lake/build/bin/patchelf')
    for n,h in {'independent':'4289f909082523b138c41fef19241eb6e11655b8e84367f8a22ac141d3214805',
                'high':'2230e4c70116471473a689fb8683032cada3a736384fd1d088a37d17bac6fc4d',
                'low':'bb946a58e3f244eab4d4536acd8c1302164d81e392ed25fde46c7e91fc5cd592'}.items():
        assert verify['sha'](w/'installed'/f'{n}.so')==h
    quote(w)
    for src in old.glob('*.lean'):shutil.copyfile(src,w/src.name)
    for src in here.glob('*.lean'):shutil.copyfile(src,w/src.name)
    run(['patch','--batch','--fuzz=0','-p0','-i',here/'io.patch'])
    if direct:
        run(['patch','--batch','--fuzz=0','-p0','-i',here/'default.patch'])
        shutil.copyfile(old/'Winner.lean',w/'Winner.lean')
        p=w/'Case.lean';s=p.read_text().replace('pick false (fun _ _ _ => Or.inl rfl) roles changed','pick roles changed');p.write_text(s)
    (w/'Joint.lean').write_text('import Audit\nimport Finite\n'+''.join('#print axioms '+n+'\n' for n in
        ('Resident.assignResident','Fit.assignSame','Fit.qualify','Resident.projected','Resident.file','Resident.packageFile')))
    for name in ['OneInput','Resident','Winner','Roster','Public','Complete','Slot','Published','AbiFile','FlagFile','ClearFile','Warning','Audit',
                 'File','Finish','Projected','Case','Fixture','Finite','Joint']:
        run(['lean','-DmaxHeartbeats=1500000','-DwarningAsError=true','-o',name+'.olean',name+'.lean'])
    installed=w/'installed'; stripped=installed/'stripped.so'; out=installed/'changed-stripped.so'
    run(['strip','--strip-all',installed/'high.so','-o',stripped])
    run(['lean','-DwarningAsError=true','Probe.lean'])
    run([editor/'.lake/build/bin/patchelf','--replace-needed','prefix-libvalue.so','libvalue.so','--output',out,stripped])
    assert values(stripped)==(17,0) and values(out)==(43,0)
    if kernel:run(['leanchecker','--fresh','Joint'])
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--editor',default=repo/'editor',type=Path);ap.add_argument('--direct',action='store_true')
    ap.add_argument('--kernel',action='store_true');a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='resident-ref-replay-') as tmp:replay(Path(tmp),a.editor.resolve(),a.direct,a.kernel)
