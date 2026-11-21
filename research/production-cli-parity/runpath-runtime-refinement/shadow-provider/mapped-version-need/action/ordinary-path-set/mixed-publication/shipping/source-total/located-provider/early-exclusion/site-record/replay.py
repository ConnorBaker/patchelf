"""Compare the site representation against a compiled early-exclusion 87a public tier."""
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
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
packet = here.parent
located = packet.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(located))
from fixtures import originals

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def ledger(path):
    return json.loads(gzip.decompress(path.read_bytes()))

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sdk", type=Path, help="Lean 4.29.1 bin directory")
parser.add_argument("repo", type=Path, help="Git repository containing the archived original ELF")
parser.add_argument("baseline", type=Path, help="complete built 87a research/production tier")
parser.add_argument("--built", type=Path, help="verify previously compiled changed artifacts")
args = parser.parse_args()
old = args.baseline.resolve()
sdk = args.sdk.resolve()
baseline = ledger(packet/"public-ledger.gz")
selected = ledger(here/"bindings.json.gz")
assert baseline.keys() == selected.keys()
changed = {k for k in baseline if baseline[k]['source'] != selected[k]['source']}
while (larger := changed | {k for k,r in baseline.items() if changed & r['deps'].keys()}) != changed:
    changed = larger
assert len(changed) == 29
def leaf(k):
    return Path(*k.split('.')).with_suffix('.lean')
def env(root, **extra):
    return dict(os.environ, LEAN_PATH=str(root), PATH=str(sdk)+os.pathsep+os.environ['PATH'], **extra)
def lean(root, cwd, *argv, **extra):
    return subprocess.check_output([sdk/'lean',*argv],cwd=cwd,env=env(root,**extra),
                                   stderr=subprocess.STDOUT,text=True)
def deps(k,root):
    result = lean(root,root,'--deps',leaf(k))
    return {'.'.join(Path(s).relative_to(root).with_suffix('').parts) for s in result.splitlines()
            if Path(s).is_relative_to(root)}

with TemporaryDirectory(prefix='provider-sites-') as temp:
    top = Path(temp)
    new = top/'lean'
    new.mkdir()
    (top/'version').write_bytes(subprocess.check_output(['git','-C',args.repo,'show','87a36c086:version']))
    for k,r in baseline.items():
        f = leaf(k)
        assert sha(old/f)==r['source'] and sha((old/f).with_suffix('.olean'))==r['artifact'],k
        assert all(baseline[d]['artifact']==v for d,v in r['deps'].items()),k
        dst = new/f
        dst.parent.mkdir(parents=True,exist_ok=True)
        if k in changed:
            shutil.copyfile(old/f,dst)
        else:
            for ext in ('.lean','.olean','.olean.private','.olean.server','.ir'):
                donor=(old/f).with_suffix(ext)
                if donor.is_file():
                    dst.with_suffix(ext).symlink_to(donor.resolve())
    subprocess.run(['patch','-p1','-i',here/'product.patch'],cwd=new,check=True)
    pending=changed.copy()
    while pending:
        ready=sorted(k for k in pending if not pending & selected[k]['deps'].keys())
        assert ready
        for k in ready:
            f=leaf(k)
            if args.built:
                for ext in ('.olean','.olean.private','.olean.server','.ir'):
                    source=(args.built/f).with_suffix(ext)
                    if source.is_file(): shutil.copyfile(source,(new/f).with_suffix(ext))
            else:
                lean(new,new,'-DwarningAsError=true','-o',f.with_suffix('.olean'),f)
        pending-=set(ready)
    for k,r in selected.items():
        f=leaf(k)
        assert sha(new/f)==r['source'] and sha((new/f).with_suffix('.olean'))==r['artifact'],k
        assert deps(k,new)==r['deps'].keys() and all(selected[d]['artifact']==a for d,a in r['deps'].items()),k
    subprocess.run([sdk/'leanchecker','OriginalCommand'],cwd=new,env=env(new),check=True)
    archive='research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/independent/versym-inputs.tar.gz'
    raw=subprocess.check_output(['git','-C',args.repo,'show','7cbfc816fe0e:'+archive])
    with tarfile.open(fileobj=io.BytesIO(raw)) as kit:
        seed=kit.extractfile('one').read()
    observations=[]
    for root,report,shape in [(old,'OldReport','Unpaired'),(new,'NewReport','Aligned')]:
        samples=top/report
        samples.mkdir()
        case_names=originals(seed,samples)
        files=case_names.split(',')
        lean(root,samples,'-DwarningAsError=true',here/(shape+'.lean'))
        role_log=lean(root,samples,'--run',here/(report+'.lean'),*files)
        produced=samples/'outputs'
        produced.mkdir()
        assert lean(root,samples,'--run',packet/'Compare.lean',samples,produced)==(packet/'comparison.log').read_text()
        observations.append((role_log,{f.name:sha(f) for f in produced.iterdir()}))
        for driver,log in [('Reached','reached'),('PackageCases','package')]:
            assert lean(root,samples,located/(driver+'.lean'),CASES=case_names)==(located/(log+'.log')).read_text()
        for name,digest in json.loads((located/'outputs.json').read_text()).items():
            assert sha(samples/name)==digest,name
    assert observations[0]==observations[1]
    print('Verified 221 sources and artifacts, 466 bindings, ordered original sites, occurrence plans, 40 mixed calls and 20 public calls per tier.')
