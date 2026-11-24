"""Check the sparse growing/retained NEEDED proof and the real public file edits."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p/'editor/proofs/SourceFile.lean').is_file())
AUTH = ROOT/'research/compact-editor/resolution-note/repeat'
OLD = 'librelocanswer.so.1'
MODULES = ['WheelDirectory', 'WheelOperands', 'WheelStage']
TAGS = ['default-fresh', 'default-resident', 'single-fresh', 'single-resident']


def compile_proofs(checkout, release, work):
    selected = json.loads((AUTH / (release+'.json')).read_text())
    measure = runpy.run_path(str(AUTH/'direct_release.py'))['measurements']
    for key, value in measure(checkout, selected['distribution']).items():
        if value != selected[key]:
            raise ValueError(f'input release differs in {key}')
    paths = [work, checkout/'.lake/build/lib/lean', checkout/'proofs/.lake/build/lib/lean',
             checkout/'proofs/.lake/packages/batteries/.lake/build/lib/lean']
    env = {**os.environ, 'LEAN_PATH': ':'.join(map(str, paths))}
    for mod in [*MODULES,'WheelAudit']:
        name = mod+'.lean'
        shutil.copyfile(HERE/name, work/name)
        sp.run(['lean','-DwarningAsError=true','-o',mod+'.olean',name],cwd=work,env=env,check=True)
    sp.run(['leanchecker','--fresh','WheelAudit'],cwd=work,env=env,check=True)
    return env


def exercise(cases, tool, work, env):
    def evaluate(source, old, new, dest):
        values = ':'.join(map(str,(source,old,new,dest)))
        return sp.check_output(['lean', HERE/'WheelProbe.lean'], cwd=work,
                               env={**env,'WHEEL_CASE':values}, text=True).strip()
    def invoke(file, search=None):
        run_env = {'LC_ALL':'C','PATH':os.defpath}
        if search is not None:
            run_env['LD_LIBRARY_PATH'] = str(search)
        return sp.run([sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).answer())',
                       file],env=run_env,capture_output=True,text=True)
    outcomes = {}
    for tag in TAGS:
        case = cases / tag
        argv = (case/'args').read_text().splitlines()
        op,old,new,force,setflag,path = argv[:-1]
        assert (op,old,force,setflag)==('--replace-needed',OLD,'--force-rpath','--set-rpath')
        mid = case/('mid.so' if (case/'mid.so').exists() else 'path-first')
        source = case/('original.so' if (case/'original.so').exists() else 'actual-input.so')
        holder = work/tag
        holder.mkdir()
        predicted = holder/'predicted'
        trace = evaluate(mid,old,new,predicted)
        again = holder/'actual'
        for flags,original in [([op,old,new],mid),(argv[:-1],source)]:
            sp.run([tool,*flags,'--output',again,original],check=True)
            assert again.read_bytes()==predicted.read_bytes()
        expected = case/'moved/relocprobe/engine.so'
        assert expected.read_bytes()==predicted.read_bytes()
        # Reinstall our independently constructed bytes at the same relative path.
        site = holder/'site'; shutil.copytree(case/'moved',site)
        engine = site/'relocprobe/engine.so'; shutil.copyfile(predicted,engine)
        graft = site/'relocprobe.libs'/new
        if not graft.is_file():
            shutil.copy2(case/'withdrawn-graft',graft)
        override = holder/'override'; override.mkdir()
        sp.run(['cc','-fPIC','-shared','-Wl,-soname,'+new,'-Wl,--version-script='+str(case/'versions'),
                '-x','c','-','-o',override/new],input=b'int relocanswer(void){return 97;}',check=True)
        assert invoke(engine).stdout=='73\n' and invoke(engine,override).stdout=='73\n'
        graft.rename(holder/'withdrawn')
        assert new in invoke(engine).stderr and invoke(engine,override).stdout=='97\n'
        versions = sp.check_output(['readelf','--version-info','--wide',engine],text=True)
        assert new in versions and 'RELOC_1' in versions
        assert ('libc.so.6' in versions)==tag.startswith('default')
        if tag=='default-fresh':
            renamed=holder/'renamed.so'
            sp.run(['objcopy','--rename-section','.dynamic=.xdynamic',mid,renamed],check=True)
            moved=holder/'renamed-edit'
            evaluate(renamed,old,new,moved)
            sp.run([tool,op,old,new,'--output',again,renamed],check=True)
            assert moved.read_bytes()==again.read_bytes()
            missing=sp.run([tool,'--print-rpath',again],capture_output=True)
            assert missing.returncode==1 and b"cannot find section '.dynamic'" in missing.stderr
        outcomes[tag] = {'mid':hashlib.sha256(mid.read_bytes()).hexdigest(),
                         'out':hashlib.sha256(engine.read_bytes()).hexdigest(),'writes':trace}
    return outcomes


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('editor',type=Path,help='built selected editor with the installed 26-root proof package')
    p.add_argument('--release',choices=['direct-resident-writes','direct-string-lookup'],default='direct-string-lookup')
    p.add_argument('--cases',type=Path,help='optional previously captured source-domain/forced-stage wheel corpus')
    args=p.parse_args();editor=args.editor.resolve();tool=editor/'.lake/build/bin/patchelf'
    with TemporaryDirectory(prefix='auditwheel-second-') as tmp:
        work=Path(tmp);env=compile_proofs(editor,args.release,work)
        cases=args.cases.resolve() if args.cases else work/'cases'
        if not args.cases:
            cases.mkdir()
            wheels=runpy.run_path(str(HERE.parent/'wheels.py'))
            for t in TAGS:
                wheels['check'](cases/t,tool,editor,t.startswith('single'),t.endswith('resident'))
        print(json.dumps(exercise(cases,tool,work,env),indent=2))

if __name__=='__main__':
    main()
