"""Rebuild the exact affected source reverse on the authenticated 0b94 grouped tier."""
import argparse,gzip,graphlib,hashlib,json,os,shutil,subprocess,tempfile
from pathlib import Path
from audit import audit,closure,sha
p=argparse.ArgumentParser()
for arg in ('parent','sdk','repo'):p.add_argument('--'+arg,type=Path,required=True)
a=p.parse_args(); here=Path(__file__).resolve().parent
repo=a.repo.resolve();parent=a.parent.resolve();sdk=a.sdk.resolve()/'bin';os.environ['PATH']=str(sdk)+os.pathsep+os.environ['PATH']
old=json.load(gzip.open(here.parent/'selected.json.gz')); target=json.load(gzip.open(here/'bindings.json.gz'))
def git(pin,path):return subprocess.check_output(['git','-C',repo,'show',pin+':'+path])
def run(*cmd,cwd,**opts):return subprocess.run(list(cmd),cwd=cwd,check=True,**opts)
with tempfile.TemporaryDirectory() as td:
    d=Path(td); w=d/'work';w.mkdir();os.environ['LEAN_PATH']=str(w)
    for name,r in old.items():
        stem=Path(*name.split('.'))
        for ext,digest in {'.lean':r['source'],'.olean':r['artifact'],**r['facets']}.items():
            src=(parent/stem).with_suffix(ext);assert sha(src)==digest,(name,ext)
            dst=(w/stem).with_suffix(ext);dst.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(src,dst)
    (d/'version').write_bytes(git('0b94babb4','version'))
    (w/'Patchelf.lean').write_bytes(git('0b94babb4','lean/Patchelf.lean'))
    for patch,strip in [(here.parent/'installed/library.patch',2),(here.parent/'installed/public.patch',1),(here/'flags.patch',2),(here/'class-proof.patch',1)]:
        run('patch','-s','-p'+str(strip),'-i',patch,cwd=w)
    for f in (here/'source').glob('*.lean'):shutil.copyfile(f,w/f.name)
    changed=set()
    for n in graphlib.TopologicalSorter({n:r['imports'] for n,r in target.items()}).static_order():
        s=Path(*n.split('.')).with_suffix('.lean')
        assert sha(w/s)==target[n]['source'],n
        if n in old and old[n]['source']==target[n]['source'] and changed.isdisjoint(target[n]['imports']):continue
        run('lean','-DwarningAsError=true','-o',s.with_suffix('.olean'),s,cwd=w);changed.add(n)
    actual=audit([w],target,sdk/'lean');assert actual==target
    for n in ['Standalone','GroupedConstruction']:run('leanchecker',n,cwd=w)
    (w/'Driver.lean').write_text('import Patchelf.Main\n')
    bas='research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386'
    pkg=bas+'/on-d9e9/retained-names/imports/combined/native/unversioned/'
    (d/'main.elf').write_bytes(git('2b4b49d3','tests/no-rpath-prebuild/no-rpath-i386'))
    for f in ('app','libconsumer.so','libdep.so'):(d/f).write_bytes(gzip.decompress(git('72240042d',pkg+f+'.gz')))
    (d/'absent.py').write_bytes(git('72240042d',bas+'/source-assessment/direct-construction/normal-product/semantic-stage/unversioned-dso/absent.py'))
    run('python3','absent.py',cwd=d)
    for r in json.loads((here/'cases.json').read_text()):
        f=r['file'];force=r['force'];text=r['text'];label=r['source'];out=d/f"{f}-{text[-1]}-{int(force)}-{label}";out.write_bytes(b'destination')
        env=dict(os.environ,LEAN_PATH=str(parent if label=='parent' else w))
        cmd=['lean','--run',w/'Driver.lean']+(['--force-rpath'] if force else [])+['--output',out,'--set-rpath',text,d/f]
        got=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True)
        assert (got.returncode,got.stderr,sha(out))==(r['status'],r['stderr'],r['sha256']),(f,text,force,label)
    cases=run('lean','-DwarningAsError=true','StandaloneCases.lean',cwd=w,env=dict(os.environ,ELF_FILES=str(d)),capture_output=True,text=True)
    assert cases.stdout==(here/'qualified.log').read_text(),cases.stdout
    print(f'{len(target)} compiler-bound modules, {len(changed)} rebuilt, both kernels, 16 literal calls, six qualifications/readbacks.')
    if a.qemu:
        from guests import check
        check(a.qemu,a.loader,a.libc,d,here)
        print('Eleven guest launches matched the installed and missing providers and the versioned bindings.')
