"""Recover the twelve changed modules from the preceding, bound c15 public proof tier."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(here.parent))
from fixtures import originals

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('--repo', type=Path, required=True)
cli.add_argument('--sdk', type=Path, required=True)
cli.add_argument('--lower', type=Path, nargs='+', required=True)
cli.add_argument('--built', type=Path, help='Verify already rebuilt candidate reverse facets instead of compiling them')
args = cli.parse_args()
pin = '87a36c08603b3eb9d66351c56a867c80dec9245e'
rows = json.loads(gzip.decompress((here/'public-ledger.gz').read_bytes()))
prior = json.loads(gzip.decompress((here.parent/'public-ledger.gz').read_bytes()))
def blob(rev, name):
    return subprocess.check_output(['git','-C',args.repo,'show',f'{rev}:{name}'])
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def leaf(name):
    return Path(*name.split('.')).with_suffix('.lean')
def donor(k):
    f = leaf(k)
    return next(d/f for d in args.lower if (d/f).is_file() and sha(d/f)==prior[k]['source']
                and (d/f).with_suffix('.olean').is_file() and sha((d/f).with_suffix('.olean'))==prior[k]['artifact'])
with tempfile.TemporaryDirectory(prefix='provider-prefilter-') as temp:
    root = Path(temp)
    work = root/'lean'
    work.mkdir()
    (root/'version').write_bytes(blob(pin,'version'))
    env = dict(os.environ, LEAN_PATH=str(work), PATH=str(args.sdk)+os.pathsep+os.environ['PATH'])
    visited = set()
    def build(k):
        if k in visited: return
        r = rows[k]
        for d,h in r['deps'].items():
            assert h==rows[d]['artifact']
            build(d)
        f = leaf(k)
        dst = work/f
        dst.parent.mkdir(parents=True,exist_ok=True)
        src = donor(k)
        if args.built and (args.built/f).is_file() and sha(args.built/f)==r['source'] and (args.built/f).with_suffix('.olean').is_file() and sha((args.built/f).with_suffix('.olean'))==r['artifact']:
            src = args.built/f
        if sha(src)==r['source'] and sha(src.with_suffix('.olean'))==r['artifact']:
            for ext in ['.lean','.olean','.olean.private','.olean.server','.ir']:
                p = src.with_suffix(ext)
                if p.is_file():
                    if k in ('OriginalCommand','Patchelf.Main'): shutil.copyfile(p,dst.with_suffix(ext))
                    else: dst.with_suffix(ext).symlink_to(p.resolve())
        else:
            if r['source']==prior[k]['source']: shutil.copyfile(src,dst)
            else: dst.write_bytes(blob(pin,'lean/'+str(f)))
            subprocess.run([args.sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],
                           cwd=work,env=env,check=True)
        assert sha(dst)==r['source'] and sha(dst.with_suffix('.olean'))==r['artifact'],k
        actual = subprocess.check_output([args.sdk/'lean','--deps',f],cwd=work,env=env,text=True)
        edges = {'.'.join(Path(s).relative_to(work).with_suffix('').parts)
                 for s in actual.splitlines() if Path(s).is_relative_to(work)}
        assert edges==set(r['deps']),k
        visited.add(k)
    build('OriginalCommand')
    assert visited==set(rows)
    for name in ['Suffix','Fields','Compare']:
        shutil.copyfile(here/(name+'.lean'),work/(name+'.lean'))
    subprocess.run([args.sdk/'lean','-DwarningAsError=true','-o','Suffix.olean','Suffix.lean'],cwd=work,env=env,check=True)
    for root_name in ['Suffix','OriginalCommand','Patchelf.Main']:
        subprocess.run([args.sdk/'leanchecker',root_name],cwd=work,env=env,check=True)
    subprocess.run([args.sdk/'lean','--run','Fields.lean'],cwd=work,env=env,check=True)
    archive='research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/independent/versym-inputs.tar.gz'
    with tarfile.open(fileobj=io.BytesIO(blob('7cbfc816fe0e4441d53f39149a01c780f62cddaf',archive))) as kit:
        seed=kit.extractfile('one').read()
    assert hashlib.sha256(seed).hexdigest()=='654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3'
    env['CASES']=originals(seed,work)
    for driver,log in [('PackageCases','package.log'),('Reached','reached.log')]:
        shutil.copyfile(here.parent/(driver+'.lean'),work/(driver+'.lean'))
        output=subprocess.run([args.sdk/'lean',driver+'.lean'],cwd=work,env=env,check=True,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True).stdout
        assert output==(here.parent/log).read_text(),driver
    for f,h in json.loads((here.parent/'outputs.json').read_text()).items():
        assert sha(work/f)==h,f
    for family,lp in [('original',os.pathsep.join(str(d.resolve()) for d in args.lower)),('gated',str(work))]:
        (root/family).mkdir()
        output=subprocess.check_output([args.sdk/'lean','--run','Compare.lean',work,root/family],
                                       cwd=work,env=dict(env,LEAN_PATH=lp),text=True)
        assert output==(here/'comparison.log').read_text(),family
    def files(d):
        return {f.name:sha(f) for f in d.iterdir()}
    assert files(root/'original')==files(root/'gated')
    print('221 nodes; 20 normal calls; 40 complete fallback comparisons')
