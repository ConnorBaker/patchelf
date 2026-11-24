"""Replay positive admission against the exact earlier proof clients and current proof package."""
import argparse, hashlib, json, os, shutil, subprocess as sp, sys, tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
repo = Path(sp.check_output(['git', '-C', here, 'rev-parse', '--show-toplevel'], text=True).strip())
prior = 'dcf73c108dd5898487b04e2fc040123352aae904'
current = '9db3d4adf8b6cc0d8835c6ed9384263aa50218ea'
def git(*args):
    return sp.check_output(['git', '-C', repo, *args])
def original(name):
    return git('show', f'{prior}:editor/proofs/{name}.lean').decode()
def materialize(work):
    # Preserve the old bodies, sharing definitions that are byte-identical or unchanged modulo proof terms.
    old = original('FittingNames')
    names = old[old.index('/-- Frame'):old.index('end FitPath')].replace('def fittingNames', 'def oldFittingNames')
    path = original('PathConstruction').replace('import FittingNames', 'import PathConstruction')
    for name, renamed in [('private def finish','def oldFinish'),('← finish ','← oldFinish '),
                          ('def fitting (','def oldFitting ('),('def certify (','def oldCertify ('),('← fittingNames','← oldFittingNames')]:
        path = path.replace(name, renamed)
    path = path[:path.index('def KeptObjects')] + names + '\n' + path[path.index('def oldFinish'):]
    path = path.replace('namespace FitPath', 'open private Image.names Image.active stringTag Row.tag Row.value readPath from Editor.Dynamic\nnamespace FitPath', 1)
    (work/'PriorPath.lean').write_text(path)
    old = original('WheelStage')
    names = old[:old.index('deriving instance')] + old[old.index('/-- Predict'):old.index('def ticket')].replace('def withNames','def oldWithNames')
    (work/'PriorNames.lean').write_text('import WheelStage\n' + names + 'end Wheel\n')
    shutil.copyfile(here/'Admission.lean', work/'Admission.lean')

    first=original('Compound');header=first[first.index('open Editor'):first.index('namespace Wheel')]
    first=first[first.index('def first '):].replace('def first (','def oldFirst (').replace('FitPath.certify','FitPath.oldCertify')
    ticket=original('WheelStage')
    ticket=ticket[ticket.index('def ticket'):].replace('def ticket','def oldTicket').replace('  withNames ','  oldWithNames ').replace('def second','def oldSecond').replace('(ticket ','(oldTicket ')
    ctor=original('WheelFile')
    ctor=ctor[ctor.index('def construct'):].replace('def construct','def oldConstruct').replace('← first src','← oldFirst src').replace('← second mid','← oldSecond mid')
    (work/'PriorWheel.lean').write_text('import WheelFile\nimport PriorNames\nimport PriorPath\n'+header+'namespace Wheel\n'+first+'\nnamespace Wheel\n'+ticket+'\nnamespace Wheel\n'+ctor)
    shutil.copyfile(here/'WheelAdmission.lean',work/'WheelAdmission.lean')

def reachable(editor,work):
    stock=git('show',prior+':research/compact-editor/version-interface/source-domain/forced-geometry/projected-rows/RootUses.lean').decode()
    audit=(editor/'proofs/Audit.lean').read_text()
    modules=sorted(p.stem for p in (editor/'proofs').glob('*.lean'))
    driver=stock[:stock.index('run_meta do')]+audit[audit.index('run_meta do'):audit.index('  for root in roots')]
    driver+='  let env ← getEnv\n  let owned := '+json.dumps(modules)+'\n'
    driver+='  for n in roots do\n    if (used env owned n {}).contains ``Wheel.withWrites then IO.println n\n'
    (work/'Reachable.lean').write_text(driver)

def windows(directory):
    from elftools.elf.elffile import ELFFile
    data = {}
    for stage in ['src','mid','out']:
        p = directory/('importer.'+stage)
        with p.open('rb') as f:
            elf=ELFFile(f)
            dynamic=elf.get_section_by_name('.dynamic')
            pool=elf.get_section_by_name('.dynstr')
            row,t, = next((i,t) for i,t in enumerate(dynamic.iter_tags()) if t.entry.d_tag in ['DT_RPATH','DT_RUNPATH'])
            data[stage]=(p.read_bytes(),pool['sh_offset']+t.entry.d_val,t.entry.d_val,pool['sh_addr']+t.entry.d_val,
                         dynamic['sh_offset']+row*dynamic['sh_entsize'],t.entry.d_tag)
    (src,i,k,va,tag,t0),(mid,j,k1,va1,tag1,t1),(out,n,k2,va2,tag2,t2)=data.values()
    end=src.index(0,i);old=src[i:end]
    path=(directory/'importer.args').read_text().splitlines()[5].encode()
    expected=path+b'\0'+b'X'*(len(old)-len(path)-1)+b'\0'
    assert len(expected)==end-i+1 and i==j and va==va1 and k==k1==k2 and tag==tag1==tag2 and n!=j
    assert (t0,t1,t2)==('DT_RUNPATH','DT_RPATH','DT_RPATH')
    assert mid[i:end+1]==out[i:end+1]==out[n:n+len(expected)]==expected
    print('retired',i,end+1,'final active',n,n+len(expected),'old/new VA',hex(va),hex(va2),
          'role word',tag,'index',k,'old bytes',len(old),'new bytes',len(path),'X fill',len(old)-len(path)-1)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('editor',type=Path)
    parser.add_argument('--package',action='store_true',help='also exercise auditwheel 6.8.2 and a retained suffix DSO')
    args=parser.parse_args();editor=args.editor.resolve();proofs=editor/'proofs'
    paths=git('ls-tree','-r','--name-only',current,'editor').decode().splitlines()
    for f in paths:
        if f.endswith(('.lean','.cpp','.toml','lean-toolchain','/check','lake-manifest.json')):
            assert (editor/Path(f).relative_to('editor')).read_bytes()==git('show',current+':'+f),f
    env=os.environ.copy();env.pop('LEAN_PATH',None)
    sp.run(['lake','-d','proofs','build'],cwd=editor,env=env,check=True)
    with tempfile.TemporaryDirectory(prefix='patchelf-names-admission-') as tmp:
        work=Path(tmp);materialize(work)
        paths=sp.check_output(['lake','env','printenv','LEAN_PATH'],cwd=proofs,env=env,text=True).strip()
        le=env|{'LEAN_PATH':str(work)+os.pathsep+paths}
        reachable(editor,work)
        uses=sp.check_output(['lean','Reachable.lean'],cwd=work,env=le,text=True).splitlines()
        print('registered callers',uses,flush=True)
        for name in ['PriorPath','PriorNames','Admission','PriorWheel','WheelAdmission']:
            sp.run(['lean','-DwarningAsError=true','-DmaxHeartbeats=2000000','-o',name+'.olean',name+'.lean'],cwd=work,env=le,check=True)
        sp.run(['leanchecker','--fresh','WheelAdmission'],cwd=work,env=le,check=True)
        if args.package:
            sp.run(['lake','build','patchelf'],cwd=editor,env=env,check=True)
            native=editor/'.lake/build/bin/patchelf'
            assert hashlib.sha256(native.read_bytes()).hexdigest()=='291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa'
            for n in ['trial','selected']:(work/n).symlink_to(native)
            sp.run([sys.executable,'-B',here.parent/'write-window/wheel.py',work,proofs],env=env,check=True)
            windows(work/'wheel')
            sp.run([sys.executable,'-B',here/'fitting.py',repo,work/'fitting',editor],env=env,check=True)
if __name__=='__main__':main()
