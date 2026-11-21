"""Warm replay. Supply the Lean SDK bin directory and a matching original package module tier."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
sys.dont_write_bytecode=True
from fixtures import fixtures

here=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('sdk',type=Path)
ap.add_argument('package',type=Path,help='original Package/Runtime/etc. sources and oleans')
ap.add_argument('lower',type=Path,help='original product sources and oleans')
args=ap.parse_args()
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
with TemporaryDirectory(prefix='retained-index-test-') as tmp:
    work=Path(tmp)
    sources=json.loads((here/'bindings.json').read_text())
    for name,(source,artifact) in sources.items():
        prefix=args.lower if name.startswith('Patchelf.') else args.package
        if name=='Stored':continue
        p=prefix.joinpath(*name.split('.'))
        assert sha(p.with_suffix('.lean'))==source and sha(p.with_suffix('.olean'))==artifact,name
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in [work,args.package,args.lower]))
    sdk=args.sdk.resolve()
    def run(*xs):
        return subprocess.check_output([sdk/'lean',*xs],cwd=work,env=env,text=True)
    repo = subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip()
    rel=(here.parent/'Stored.lean').relative_to(repo)
    old=subprocess.check_output(['git','-C',repo,'show',f'29ab65ee9:{rel}'])
    (work/'Stored.lean').write_bytes(old)
    assert sha(work/'Stored.lean')==sources['Stored'][0]
    run('-DwarningAsError=true','-o','Stored.olean','Stored.lean')
    assert sha(work/'Stored.olean')==sources['Stored'][1]
    fixtures(work)
    (work/'Apply.lean').write_bytes(subprocess.check_output(['git','-C',repo,'show',f'29ab65ee9:{rel.parent}/Apply.lean']))
    for src,expected in [('valid',0),('partial',1)]:
        out=work/'published'
        out.write_bytes(b'sentinel')
        result=subprocess.run([sdk/'lean','--run','Apply.lean',src,'Z',out],cwd=work,env=env,capture_output=True)
        assert result.returncode==expected,(src,result.stdout,result.stderr)
        if expected:
            assert result.stderr.strip()==b'unlicensed path fields or incompatible original reads' and out.read_bytes()==b'sentinel'
        else:
            assert sha(out)==json.loads((here/'outputs.json').read_text())['valid.selected']
    run('-DwarningAsError=true',here/'Scalar.lean')
    assert run('-DwarningAsError=true','--run',here/'Check.lean','valid','partial')==(here/'observations.log').read_text()
    assert not (work/'partial.selected').exists()
    outputs=json.loads((here/'outputs.json').read_text())
    for f,digest in outputs.items():
        assert sha(work/f)==digest,f
    for f,after,pos,v in [('valid','selected',64944,73),('valid','later',64945,1),('partial','later',64945,1)]:
        a,b=(work/f).read_bytes(),(work/(f+'.'+after)).read_bytes()
        assert len(a)==len(b) and [i for i in range(len(a)) if a[i]!=b[i]]==[pos] and b[pos]==v
    print('Both original admissions, exact refusal, both reopened later outputs, low-byte query, published bytes, and scalar controls matched.')
