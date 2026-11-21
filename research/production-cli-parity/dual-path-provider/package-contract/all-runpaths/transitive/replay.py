"""Apply the published constructor on fresh C code and run the moved dependency closure."""
import argparse
import hashlib
import json
import os
import shutil
import subprocess as sp
import sys
import tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(here.parent))
from product import product

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("lower",nargs="?",type=Path,help="reuse a verified product prefix")
parser.add_argument("sdk",type=Path,help="Lean 4.29.1 SDK bin directory")
args=parser.parse_args()
sdk=args.sdk.resolve()
repo=Path(sp.check_output(['git','rev-parse','--show-toplevel'],cwd=here,text=True).strip())
common='research/production-cli-parity/dual-path-provider'
head='83a98b768'
parent='2be342edbe823b40a4f82661d99a322d0b20e437'
store=Path('/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib')
localpath='$ORIGIN/../lib'
def read(src):
    b=src.read_bytes()
    return hashlib.sha256(b).hexdigest()
def run(*args,**kwargs):return sp.run(args,check=True,capture_output=True,**kwargs)
def source(pin,part):return run('git','-C',repo,'show',pin+':'+common+'/'+part).stdout

def prepare(root):
    work=root/'upper';work.mkdir()
    lower=args.lower.resolve() if args.lower is not None else root/'lower'
    env=os.environ|{'LEAN_PATH':str(work)+':'+str(lower),'PATH':str(sdk)+':'+os.environ['PATH']}
    records=json.loads(source(head,'package-contract/all-runpaths/bindings.json'))
    product(repo,sdk,lower,records,args.lower is None,env)
    for n in ['Selected','Runtime','Qualify','Election','Decode','SourceAction','Package','Apply']:
        old=n in ['Selected','Runtime','Qualify']
        sub='normalize/selector' if n=='Selected' else 'package-contract/retag' if old else 'package-contract/all-runpaths'
        f=work/(n+'.lean');f.write_bytes(source(parent if old else head,sub+'/'+f.name))
        run(sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f,cwd=work,env=env)
        if n in records: assert read(f)==records[n]['source'] and read(f.with_suffix('.olean'))==records[n]['olean']
    run(sdk/'leanchecker','Package',cwd=work,env=env)
    return work,env

def exercise(root):
    work,env=prepare(root)
    pkg=root/'pkg'; ext=root/'external'
    for d in [pkg/'bin',pkg/'lib',ext,pkg/'private']:d.mkdir(parents=True)
    for d,value in [(pkg/'lib',11),(ext,22),(pkg/'private',33)]:
        run('cc','-shared','-fPIC','-nostdlib','-Wl,-soname,libordchild.so','-o',d/'libordchild.so','-xc','-',
            input=f'int value(void){{return {value};}}'.encode())
    bridge=pkg/'lib/libordbridge.so'
    for label,extra in [('none',[]),('own',['-Wl,-rpath,$ORIGIN/../private'])]:
        run('cc','-shared','-fPIC','-nostdlib','-Wl,-soname,libordbridge.so','-o',bridge,'-xc','-',*extra,
            '-L'+str(pkg/'lib'),'-l:libordchild.so',input=b'extern int value(void); int from_bridge(void){return value();}')
        shutil.copyfile(bridge,root/label)
    shutil.copyfile(root/'none',bridge);shutil.copyfile(store/'libc.so.6',pkg/'lib/libc.so.6')
    exe=pkg/'bin/main';out=pkg/'bin/repaired'
    run('cc',here/'main.c','-o',exe,'-L'+str(pkg/'lib'),'-Wl,-rpath,'+localpath,
        '-Wl,--dynamic-linker,'+str(store/'ld-linux-aarch64.so.1'),'-Wl,-rpath-link,'+str(pkg/'lib'),'-l:libordbridge.so')
    result=sp.run([sdk/'lean','--run',work/'Apply.lean',exe,localpath,out],cwd=work,env=env,capture_output=True)
    assert result.returncode==0,result.stderr
    out.chmod(0o755);a,b=exe.read_bytes(),out.read_bytes()
    changes=[(i,v,w) for i,(v,w) in enumerate(zip(a,b)) if v!=w]
    assert len(a)==len(b) and len(changes)==1 and changes[0][1:]==(29,15)
    for file, expected_tag in [(exe, 'RUNPATH'), (out, 'RPATH')]:
        entries = run('readelf', '-dW', file, text=True).stdout.splitlines()
        path_entry, = [row for row in entries if '(RUNPATH)' in row or '(RPATH)' in row]
        assert f'({expected_tag})' in path_entry and f'[{localpath}]' in path_entry
    moved=root/'moved';pkg.rename(moved)
    obs={'source':hashlib.sha256(a).hexdigest(),'repaired':hashlib.sha256(b).hexdigest(),'changes':changes,'cases':{}}
    for kind in ['none','own']:
        bridge=moved/'lib/libordbridge.so';shutil.copyfile(root/kind,bridge)
        tags=run('readelf','-dW',bridge,text=True).stdout
        assert ('RUNPATH' in tags)==(kind=='own') and '(RPATH)' not in tags and 'Shared library: [libordchild.so]' in tags
        for main in ['main','repaired']:
            for competitor in [False,True]:
                for remove in [False,True]:
                    local=moved/('private' if kind=='own' else 'lib')/'libordchild.so'
                    if remove:local.rename(local.with_suffix('.held'))
                    try:
                        e={'LC_ALL':'C'}|({'LD_LIBRARY_PATH':str(ext)} if competitor else {})
                        proc=sp.run([moved/'bin'/main],env=e,text=True,capture_output=True)
                    finally:
                        if remove:local.with_suffix('.held').rename(local)
                    if kind=='own':
                        want=22 if competitor else 33 if not remove else None
                    else:want=11 if main=='repaired' and not remove else 22 if competitor else None
                    record={'rc':proc.returncode}
                    if want is None:
                        assert proc.returncode==127 and 'libordchild.so' in proc.stderr,proc
                        record['missing']='libordchild.so'
                    else:
                        ls=proc.stdout.splitlines()
                        assert proc.returncode==0 and int(ls[0])==want,(kind,main,competitor,remove,proc)
                        paths=[str(Path(p).resolve().relative_to(root)) for p in ls[1:]]
                        assert paths==['moved/lib/libordbridge.so',{11:'moved/lib',22:'external',33:'moved/private'}[want]+'/libordchild.so'],paths
                        record.update(value=want,mapped=paths)
                    obs['cases'][f'{kind},{main},external={competitor},withdrawn={remove}']=record
    return obs

with tempfile.TemporaryDirectory() as temp:print(json.dumps(exercise(Path(temp)),indent=2))
