"""Build the original and proposed editors, run the two packages and check the three migration equations."""
from pathlib import Path
import hashlib, os, re, shutil, subprocess as sp, sys, tempfile

packet = Path(__file__).resolve().parent
base = '23ac8a636906302ebc9ca9542e321f782f502891'
stock = '7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b'
trial = '37f2143c2b71129c28c8e50921b9bcf5c097dbc4bd416bae5e3acda31d527b3a'
def run(*args, cwd=None, **kwargs):
    return sp.run(list(map(str,args)),cwd=cwd,check=True,**kwargs)
def output(*args,**kwargs):
    return run(*args,capture_output=True,text=True,**kwargs).stdout

repo = Path(output('git','-C',packet,'rev-parse','--show-toplevel').strip())
def original(module):
    return output('git','-C',repo,'show',base+':editor/'+module+'.lean')
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def cost(w):
    files=output('git','-C',repo,'ls-tree','-r','--name-only',base,'editor').splitlines()
    modules={}
    for f in map(Path,files):
        if f.suffix=='.lean' and f.name!='lakefile.lean':
            root=Path('editor/proofs') if f.is_relative_to('editor/proofs') else Path('editor')
            modules['.'.join(f.relative_to(root).with_suffix('').parts)]=w/f
    def closure(top):
        seen=set()
        def visit(k):
            if k not in modules or k in seen: return
            seen.add(k)
            for child in re.findall(r'^import ([\w.]+)',modules[k].read_text(),re.M): visit(child)
        visit(top)
        return sum(len(modules[k].read_text().splitlines()) for k in seen if k!='Audit')
    extra=['editor/proofs/'+s for s in ['Audit.lean','check','lakefile.toml','lake-manifest.json']]
    support=sum(len((w/s).read_text().splitlines()) for s in extra+['editor/Editor/output.cpp','editor/lakefile.lean'])
    return closure('Main'),closure('Audit'),closure('Audit')+support
def compare(w, counts=(4142,7416,7676), growth=False, package=None, extra_kernel=None):
    editor=w/'editor';proofs=editor/'proofs'
    run('git','-C',repo,'archive','-o',w/'src.tar',base,'editor')
    run('tar','xf',w/'src.tar','-C',w)
    donor=repo/'editor/proofs/.lake/packages/batteries'
    if donor.is_dir():
        local=proofs/'.lake/packages/batteries';local.parent.mkdir(parents=True)
        run('git','clone','-q','--shared',donor,local)
        run('git','-C',local,'remote','set-url','origin','https://github.com/leanprover-community/batteries')
        run('git','-C',local,'checkout','--detach','-q','4af7237d146261353907b06a01b6f3fc06cfa067')
    native=editor/'.lake/build/bin/patchelf'
    run('lake','build','patchelf',cwd=editor)
    assert sha(native)==stock
    shutil.copy2(native,w/'selected')
    print('stock',cost(w),flush=True)
    assert cost(w)==counts
    if '--proof-only' in sys.argv[1:]:
        run('git','apply',packet.parent/'field-proposals/direct-caller.patch',cwd=w)
        print('proof-only',cost(w),flush=True)
        assert cost(w)==(counts[0],counts[1]-14,counts[2]-14)
        run('./proofs/check',cwd=editor)
        return
    run('git','apply',packet/'shared.patch',cwd=w)
    print('shared',cost(w),flush=True)
    assert cost(w)==(counts[0]+19,counts[1]-14,counts[2]-14)
    run('lake','build','patchelf',cwd=editor)
    assert sha(native)==trial
    shutil.copy2(native,w/'trial')
    run('./proofs/check',cwd=editor)
    run(sys.executable,'-B',packet/'cases.py',w)
    for name,expected in [('grown', ', true)' if growth else '(none, false)'),('short','(some 11), true')]:
        data=output('lake','env','lean',packet/'Probe.lean',cwd=proofs,env=os.environ|{'PLAN_ELF':str(w/'cases'/(name+'.so')),'PLAN_NAME':(w/'cases/new').read_text()})
        print(data,end='')
        assert expected in data
    if package is not None:
        package(w,proofs)
    # Exercise the unmodified historical theorem signatures without charging the test twice.
    scalars=original('proofs/FileRealization')
    pos=scalars.index(' := by',scalars.index('    (fixed :'))+len(' := by')
    scalar=(scalars[:pos]+(packet/'FormerCall.inc').read_text()+scalars[scalars.index('theorem fileRealization'):]).replace('import FileReading','import FileRealization',1)
    (proofs/'Scalar.lean').write_text(scalar)
    wheel=original('proofs/WheelStage')
    old=wheel[wheel.index('def withNames'):wheel.index('def ticket')].replace('def withNames','private def oldWithNames',1)
    (proofs/'Admission.lean').write_text('import WheelStage\nimport Scalar\n'+wheel[wheel.index('open Editor Header'):wheel.index('deriving instance')]+old+(packet/'Ticket.inc').read_text())
    first=original('proofs/ForceStage').replace('namespace FitPath','namespace FormerFitPath',1).replace('end FitPath','end FormerFitPath',1)
    (proofs/'StageAdmission.lean').write_text('import Admission\nimport ForceStage\n'+first[first.index('open Editor'):]+(packet/'Fitting.inc').read_text())
    for m in ['Scalar','Admission','StageAdmission']:
        result=output('lake','env','lean','-R','.','-DwarningAsError=true','-o','.lake/build/lib/lean/'+m+'.olean',m+'.lean',cwd=proofs)
        print(result,end='')
        if m!='Scalar': assert 'depends on axioms: [propext, Classical.choice, Quot.sound]' in result
    run('lake','env','leanchecker','--fresh','StageAdmission',cwd=proofs)
    if extra_kernel is not None:
        extra_kernel(proofs)
    dynamic=original('Editor/Dynamic')
    before=dynamic[dynamic.index('def realize ('):dynamic.index('def edit (')].replace('def realize (','private def formerRealize (',1)
    f=editor/'Editor/Dynamic.lean'
    with f.open('a') as src: src.write('\nnamespace Editor.Dynamic\nopen Header (Writes emit Area Entry)\n'+before+(packet/'Realize.inc').read_text())
    run('lake','build','Editor.Dynamic',cwd=editor)
    run('lake','env','leanchecker','--fresh','Editor.Dynamic',cwd=editor)
if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='patchelf-name-assignment-replay-') as scratch:
        compare(Path(scratch))
