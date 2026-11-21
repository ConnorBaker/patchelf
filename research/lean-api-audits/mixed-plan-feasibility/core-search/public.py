"""Rebind the existing two-operand public theorem on the direct-search product."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
import runpy

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
for key in ['repo','sdk']:
    parser.add_argument(key,type=Path)
parser.add_argument('--baseline',type=Path)
parser.add_argument('--built',type=Path)
args=parser.parse_args()
repo=args.repo.resolve()
shared=((repo/'research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need'
         /'action/ordinary-path-set/mixed-publication/shipping/source-total/located-provider'))
operand=shared/'early-exclusion/path-operand'
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def blob(pin,key):return subprocess.check_output(['git','-C',repo,'show',f'{pin}:{key}'])
old=json.loads(gzip.decompress((here/'baseline-public.json.gz').read_bytes()))
new=json.loads(gzip.decompress((here/'public.json.gz').read_bytes()))
product='625cb05dc30527de7400a82997c75941fe746396'
with tempfile.TemporaryDirectory(prefix='mixed-core-public-') as temp:
    root=Path(temp); work=root/'lean';work.mkdir()
    (root/'version').write_bytes(blob(product,'version'))
    env=dict(os.environ,LEAN_PATH=str(work),PATH=str(args.sdk)+os.pathsep+os.environ['PATH'])
    done=set()
    def build(k):
        if k in done:return
        r=new[k]
        for dep,h in r['deps'].items():
            assert new[dep]['artifact']==h
            build(dep)
        f=Path(*k.split('.')).with_suffix('.lean')
        p=work/f;p.parent.mkdir(parents=True,exist_ok=True)
        donor=None
        if args.built:
            warm=args.built/f
            if warm.exists() and digest(warm)==r['source'] and warm.with_suffix('.olean').exists() and digest(warm.with_suffix('.olean'))==r['artifact']:
                donor=warm
        if donor is None:
            assert args.baseline is not None,'supply the bound baseline for '+k
            donor=args.baseline/f
            assert (digest(donor),digest(donor.with_suffix('.olean')))==(old[k]['source'],old[k]['artifact']),k
        if digest(donor)==r['source'] and digest(donor.with_suffix('.olean'))==r['artifact']:
            for ext in ['.lean','.olean','.olean.private','.olean.server','.ir']:
                a=donor.with_suffix(ext)
                if a.exists():
                    if k in ('OriginalCommand','Patchelf.Main'):shutil.copyfile(a,p.with_suffix(ext))
                    else:p.with_suffix(ext).symlink_to(a.resolve())
        else:
            if r['source']==old[k]['source']:shutil.copyfile(donor,p)
            else:p.write_bytes(blob(product,'lean/'+str(f)))
            subprocess.run(['lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],cwd=work,env=env,check=True)
        assert digest(p)==r['source'] and digest(p.with_suffix('.olean'))==r['artifact'],k
        paths=subprocess.check_output(['lean','--deps',f],cwd=work,env=env,text=True).splitlines()
        names={'.'.join(Path(i).relative_to(work).with_suffix('').parts) for i in paths if Path(i).is_relative_to(work)}
        assert names==set(r['deps']),k
        done.add(k)
    build('OriginalCommand')
    assert done==set(new)
    subprocess.run(['leanchecker','OriginalCommand','Patchelf.Main'],cwd=work,env=env,check=True)
    archive='research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/independent/versym-inputs.tar.gz'
    with tarfile.open(fileobj=io.BytesIO(blob('7cbfc816fe0e4441d53f39149a01c780f62cddaf',archive))) as tar:
        seed=tar.extractfile('one').read()
    assert hashlib.sha256(seed).hexdigest()=='654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3'
    runpy.run_path(str(shared/'fixtures.py'))['originals'](seed,work)
    shutil.copyfile(operand/'Operands.lean',work/'Operands.lean')
    run=subprocess.run(['lean','-DwarningAsError=true','Operands.lean'],cwd=work,env=env,check=True,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    assert run.stdout==(operand/'operands.log').read_bytes()
    for name,h in json.loads((operand/'outputs.json').read_text()).items():assert digest(work/name)==h,name
    print('221 modules, 466 direct project bindings; nine normal commands/qualified results and files matched')
