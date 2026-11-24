"""Check both source qualifiers on one authenticated release."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE.parent/'replay.py'))
ROOT = base['ROOT']


def compile_at(work, env, modules):
    for mod in modules:
        sp.run(['lean','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean'],cwd=work,env=env,check=True)


def exercise(editor, captures):
    with TemporaryDirectory(prefix='auditwheel-resident-join-') as tmp:
        root=Path(tmp)
        before=root/'before';before.mkdir()
        old=base['compile_proofs'](editor,'direct-string-lookup',before)
        work=root/'shared';work.mkdir()
        for mod in base['MODULES']:
            shutil.copyfile(before/(mod+'.lean'),work/(mod+'.lean'))
        for mod in ['SourceFile','Audit']:
            shutil.copyfile(editor/'proofs'/(mod+'.lean'),work/(mod+'.lean'))
        shutil.copyfile(HERE/'SharedAudit.lean',work/'SharedAudit.lean')
        sp.run(['patch','-s','-p1','-i',HERE/'shared.patch'],cwd=work,check=True)
        lib=root/'kept';lib.mkdir()
        removed={'NeededGeometry','NeededOperands','ResidentNames','SourceFile','Audit'}
        for p in (editor/'proofs/.lake/build/lib/lean').glob('*.olean'):
            if p.stem not in removed:
                shutil.copyfile(p,lib/p.name)
        new={**os.environ,'LEAN_PATH':':'.join(map(str,[work,editor/'.lake/build/lib/lean',lib,
                                      editor/'proofs/.lake/packages/batteries/.lake/build/lib/lean']))}
        compile_at(work,new,[*base['MODULES'],'SourceFile','Audit','SharedAudit'])
        sp.run(['leanchecker','--fresh','SharedAudit'],cwd=work,env=new,check=True)
        binary=editor/'.lake/build/bin/patchelf'
        cases=captures or root/'wheels'
        if not captures:
            cases.mkdir()
            wheel=runpy.run_path(str(HERE.parent.parent/'wheels.py'))
            for tag in base['TAGS']:
                wheel['check'](cases/tag,binary,editor,tag.startswith('single'),tag.endswith('resident'))
        output=base['exercise'](cases,binary,work,new)
        def resident(src,original,newname,which,env):
            dest=root/('result-'+which);dest.unlink(missing_ok=True)
            key=':'.join(map(str,[src,original,newname,dest]))
            msg=sp.check_output(['lean',HERE/'ResidentProbe.lean'],cwd=root,env={**env,'RESIDENT_CASE':key},text=True).strip()
            return msg,dest.read_bytes() if dest.exists() else None
        def compare(src,original,newname):
            a=resident(src,original,newname,'old',old)
            b=resident(src,original,newname,'new',new)
            assert a==b,(src,a[0],b[0])
            return a
        for tag in base['TAGS']:
            case=cases/tag
            _,src,newname,*_= (case/'args').read_text().splitlines()
            for phase,choices in [('initial',['original.so','actual-input.so']),('forced',['mid.so','path-first'])]:
                file=next(case/f for f in choices if (case/f).exists())
                msg,_=compare(file,src,newname)
                output[tag][phase+' exact resident']=msg
                if phase=='forced':
                    assert msg=='declined'
        independent=next(ROOT.glob('research/compact-editor/**/resident/independent.py'))
        gnu=runpy.run_path(str(independent));donors=root/'gnu';donors.mkdir()
        for tag,src in gnu['prepare'](donors):
            msg,data=compare(src,gnu['original_name'],gnu['requested'])
            assert data is not None and gnu['probe'](src).stdout=='31 107\n'
            target=donors/'result.so'
            sp.run([binary,'--replace-needed',gnu['original_name'],gnu['requested'],'--output',target,src],check=True)
            assert target.read_bytes()==data and gnu['probe'](target).stdout=='79 107\n'
            output[tag]=msg
        print(json.dumps(output,indent=2))


if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('editor',type=Path);args.add_argument('--cases',type=Path)
    cfg=args.parse_args()
    exercise(cfg.editor.resolve(),cfg.cases.resolve() if cfg.cases else None)
