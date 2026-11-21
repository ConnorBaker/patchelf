"""Rebuild the fitting package certificate from Git and run it on a file or on the matched cases."""
import argparse,json,os,shutil,subprocess as sp,sys,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
shared=here.parent;stored=shared.parent;package=stored.parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(package))
from product import product
from graph import graph

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('sdk',type=Path);p.add_argument('--lower',type=Path)
p.add_argument('--apply',nargs=3,metavar=('SOURCE','RPATH','DESTINATION'))
a=p.parse_args();sdk=a.sdk.resolve()
repo=Path(sp.check_output(['git','rev-parse','--show-toplevel'],cwd=here,text=True).strip())
expected=json.loads((here/'union.json').read_text())
def blob(pin,path):return sp.check_output(['git','-C',repo,'show',pin+':'+str(path.relative_to(repo))])
with tempfile.TemporaryDirectory(prefix='projected-fitting-') as tmp:
    work=Path(tmp)/'proof';work.mkdir()
    lower=Path(tmp)/'product'
    if a.lower:
        for n in expected:
            if n.startswith('Patchelf.') and n!='Patchelf.Elf.SourceInsertion.AssignedSlice':
                prefix=Path(*n.split('.')); (lower/prefix.parent).mkdir(parents=True,exist_ok=True)
                for f in (a.lower.resolve()/prefix.parent).glob(prefix.name+'.*'):
                    shutil.copyfile(f,lower/prefix.parent/f.name)
    env=os.environ|{'LEAN_PATH':f'{work}:{lower}','PATH':f'{sdk}:'+os.environ['PATH'],'PYTHONDONTWRITEBYTECODE':'1'}
    def run(*cmd,**kw):return sp.run(cmd,cwd=work,env=env,check=True,**kw)
    product(repo,sdk,lower,json.loads((package/'bindings.json').read_text()),not a.lower,env)
    name='Patchelf/Elf/SourceInsertion/AssignedSlice'
    # Keep the product namespace in one temporary root, including when reusing a read-only donor.
    f=lower/(name+'.lean'); f.parent.mkdir(parents=True);f.write_bytes(blob('027bebb85',repo/'lean'/(name+'.lean')))
    sp.run([sdk/'lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],cwd=lower,env=env,check=True)
    for n in ['Selected','Runtime','Qualify','Election','SourceAction','Package','RowEdit','Stored','ApplyFile','TagFile','StoredFile']:
        if n=='Selected': d,pin=package.parents[1]/'normalize/selector','2be342edb'
        elif n in ['Runtime','Qualify']: d,pin=package.parent/'retag','2be342edb'
        elif n in ['RowEdit','Stored']: d,pin=stored,'f04c68c2f'
        elif n.endswith('File'): d,pin=shared,'5d12fa071'
        else:d,pin=package,'83a98b768'
        (work/(n+'.lean')).write_bytes(blob(pin,d/(n+'.lean')))
    for pin,f in [('c417e2003',package/'independent-readers/two-indices.patch'),('5d12fa071',shared/'shared.patch')]:
        run('patch','-s','-p1',input=blob(pin,f))
    run('patch','-s','-p1','-i',here/'project.patch')
    for n in ['Fit','FitFile']:(work/(n+'.lean')).write_bytes((here/(n+'.lean')).read_bytes())
    needed={}
    def compile(n):
        if n in needed:return
        for dep in expected[n]['deps']:compile(dep)
        if not n.startswith('Patchelf.'):run(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
        needed[n]=expected[n]
    roots=['FitFile'] if a.apply else ['FitFile','StoredFile','TagFile']
    for n in roots:compile(n);run(sdk/'leanchecker',n)
    assert graph(roots,sdk,work,lower)==needed
    if a.apply:
        src,w,dst=a.apply
        raise SystemExit(sp.run([sdk/'lean','--run','FitFile.lean',Path(src).resolve(),w,Path(dst).absolute()],cwd=work,env=env).returncode)
    result=run(sys.executable,here/'cases.py',sdk,work,lower,capture_output=True)
    assert json.loads(result.stdout)==json.loads((here/'results.json').read_text())
    print('PASS three kernels, matched source graph, eight original package controls')
