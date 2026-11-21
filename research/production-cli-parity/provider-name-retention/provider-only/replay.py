"""Warm, source-bound replay. Only the dependencies named by the ledgers are used."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

q=Path(__file__).resolve().parent
k=q.parent
parser=argparse.ArgumentParser()
for name in ('repo','sdk','donor'):
    parser.add_argument('--'+name,required=True,type=lambda s:Path(s).resolve())
parser.add_argument('--proof',type=lambda s:Path(s).resolve(),help='Optional verified warm external proof prefix; by default compile 59 archived research sources')
parser.add_argument('--qemu',type=lambda s:Path(s).resolve())
parser.add_argument('--sysroot',type=lambda s:Path(s).resolve())
a=parser.parse_args()
assert (a.qemu is None)==(a.sysroot is None)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pin='61618e9d1aff249ccc9ca1b4a0ad9e598de9aafd'
parent='ecbf89d1ce11f91affeb7249590cf8fada1bda22'
def git(rev,f):
    return subprocess.check_output(['git','-C',a.repo,'show',rev+':'+str(f)])
def ledger(p):
    return json.load(gzip.open(q/p))
def env(*paths):
    return {**os.environ,'PATH':str(a.sdk)+':'+os.environ['PATH'],'LEAN_PATH':os.pathsep.join(map(str,paths)),'PYTHONDONTWRITEBYTECODE':'1'}
def symlink(f,target):
    target.parent.mkdir(exist_ok=True,parents=True)
    target.symlink_to(f)
def lean(layer,f,*paths):
    subprocess.run([a.sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],cwd=layer,env=env(*paths),check=True,stdout=subprocess.PIPE)
def paths(n):
    return Path(n.replace('.','/')+'.lean')
def unpack(archive,dest):
    with tarfile.open(archive) as ar:ar.extractall(dest,filter='data')
with tempfile.TemporaryDirectory(prefix='provider-only-') as temp:
    d=Path(temp);s=d/'next';u=d/'upper';u.mkdir();base=d/'base';base.symlink_to(a.donor)
    baseline=ledger('parent.gz');selected=ledger('normal.gz');proof=ledger('public-bound.gz')
    changed=['Patchelf.Elf.MixedPathSpelling','Patchelf.CLI.Flags','Patchelf.Main']
    (d/'version').write_bytes(git(pin,'version'))
    for n,r in baseline.items():
        f=paths(n);source=a.donor/f
        assert sha(source)==r['source']
        if n.startswith('Patchelf.'):assert source.read_bytes()==git(parent,'lean/'+str(f))
        for ext in ['.lean',*{'.olean':r['artifact'],**r['facets']}]:
            old=source.with_suffix(ext);target=(s/f).with_suffix(ext)
            if ext!='.lean':assert sha(old)=={'.olean':r['artifact'],**r['facets']}[ext]
            if n not in changed:symlink(old,target)
        if n in changed:
            (s/f).parent.mkdir(parents=True,exist_ok=True);(s/f).write_bytes(git(pin,'lean/'+str(f)))
    for n in changed:lean(s,paths(n),s)
    sys.path.insert(0,str(k/'partial'));from audit import run
    assert run(a.repo,q/'parent.gz',s,a.sdk,pin)==selected
    todo={n for n in proof if n not in selected and n.startswith(('Patchelf.','Cli.'))}
    while todo:
        for n in sorted(todo):
            if set(proof[n]['direct']) & todo:continue
            f=paths(n);aux=q/'aux'/f
            (s/f).write_bytes(aux.read_bytes() if aux.exists() else git(pin,'lean/'+str(f)));lean(s,f,s)
            assert sha((s/f).with_suffix('.olean'))==proof[n]['artifact'];todo.remove(n);break
        else:raise ValueError(todo)
    unpack(q/'proof-sources.tar.gz',u);shutil.copy(q/'StandaloneProvider.lean',u)
    todo={n for n in proof if not n.startswith(('Patchelf.','Cli.'))}
    def comp(n):
        f=paths(n);assert sha(u/f)==proof[n]['source']
        if a.proof and n!='StandaloneProvider' and (p:=a.proof/f.with_suffix('.olean')).exists() and sha(p)==proof[n]['artifact']:
            for ext in ['.olean','.ir','.olean.private','.olean.server']:
                if (p:=a.proof/f.with_suffix(ext)).exists():symlink(p,(u/f).with_suffix(ext))
        else:lean(u,f,u,s)
        assert sha((u/f).with_suffix('.olean'))==proof[n]['artifact'],n
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
        while todo:
            ready=sorted(n for n in todo if not(set(proof[n]['direct']) & todo));assert ready
            list(ex.map(comp,ready));todo.difference_update(ready)
    for n,r in proof.items():
        f=paths(n);p=s if n.startswith(('Patchelf.','Cli.')) else u
        assert sha(p/f)==r['source'] and sha((p/f).with_suffix('.olean'))==r['artifact']
        output=subprocess.check_output([a.sdk/'lean','--deps',f],cwd=p,env=env(u,s),text=True)
        deps={'.'.join(path.relative_to(scope).with_suffix('').parts):sha(path) for line in output.splitlines() for path in [Path(line)] for scope in [u,s] if path.is_relative_to(scope)}
        assert deps==r['direct'],n
    subprocess.run([a.sdk/'leanchecker','StandaloneProvider'],env=env(u,s),check=True)
    fixture=d/'grid/area/cases';fixture.mkdir(parents=True);unpack(k/'fixtures.tar.gz',fixture)
    area=fixture.parent;shutil.copy(k/'grid.py',area);subprocess.run([sys.executable,area/'grid.py'],check=True)
    shutil.copy(fixture/'6ffffefc.linked',d/'original')
    for prefix,receipt in [(base,'old.log'),(s,'new.log')]:
        out=subprocess.check_output([a.sdk/'lean','-DwarningAsError=true',q/'Reopen.lean'],cwd=d,env=env(prefix),stderr=subprocess.STDOUT)
        assert out==(q/receipt).read_bytes(),receipt
    out=subprocess.check_output([a.sdk/'lean','-DwarningAsError=true',q/'Original.lean'],cwd=d,env=env(u,s),stderr=subprocess.STDOUT)
    assert out==(q/'decisions').read_bytes()
    for name,h in json.loads((q/'files.json').read_text()).items():assert sha(d/name)==h,name
    subprocess.run([sys.executable,q/'matrices.py',k],cwd=d,env={**env(s),'LEAN_SDK_BIN':str(a.sdk)},check=True)
    assert json.loads((d/'matrices.json').read_text())==ledger('matrices.json.gz')
    if a.qemu:
        results=[]
        for label,source in [('orig','pathless.src'),('new','pathless.normal')]:
            for mode in ['lazy','eager']:
                for withdraw in [False,True]:
                    with tempfile.TemporaryDirectory(dir=d) as move:
                        root=Path(move)/'relocated package';(root/'lib').mkdir(parents=True)
                        deps=root/'dependencies';shutil.copytree(fixture/'a',deps)
                        if withdraw:(deps/'foo.so').unlink()
                        app=root/'lib/app';shutil.copy(d/source,app);app.chmod(0o755)
                        proc=subprocess.run([a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(deps),*(['-E','LD_BIND_NOW=1'] if mode=='eager' else []),app],capture_output=True,text=True)
                        results.append(dict(phase=label,mode=mode,withdraw=withdraw,code=proc.returncode,stdout=proc.stdout,stderr=proc.stderr.replace(str(root),'$PKG')))
        assert results==json.loads((q/'guest.json').read_text())
    print('Verified ordinary Main, source-derived standalone publication, normal and public compiler bindings, 73 paired prior controls.')
