"""Rebuild the two object-support leaves on a bound 74a20684 staged mover."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def materialize(repo,here,stage):
    source=repo/'research/production-cli-parity/installed-nix-version-needs/growing-objects-source/source/ObjectInterpreter.lean'
    assert sha(source)=='2305786ed861813fcb64ffc1e7cb29c8767bee0fb8b89b692dd26f3e537342fb'
    text=source.read_text()
    assert text.startswith('import GrowthLinked\n')
    (stage/'ObjectInterpreter.lean').write_text(text.removeprefix('import GrowthLinked\n'))
    shutil.copyfile(here/'MovedObjects.lean',stage/'MovedObjects.lean')
    shutil.copyfile(here/'ProtectionCases.lean',stage/'ProtectionCases.lean')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for n in ('sdk','upper','lower','libzstd'): parser.add_argument(n,type=Path)
    a=parser.parse_args()
    sdk,upper,lower,zstd=(x.resolve() for x in [a.sdk,a.upper,a.lower,a.libzstd])
    here=Path(__file__).resolve().parent
    repo=Path(subprocess.check_output(['git','rev-parse','--show-toplevel'],cwd=here,text=True).strip())
    binding=here.parent/'bindings-74.json.gz'
    assert sha(binding)=='72c4c5295db886ba9762bca6436fd1756769db2c3ed0da668faa4b9c36aaaf3d'
    parent=json.loads(gzip.decompress(binding.read_bytes()))
    extra=json.loads((here/'results.json').read_text())
    assert sha(zstd)==extra['zstd']['original']
    with tempfile.TemporaryDirectory(prefix='moved-object-') as work:
        d=Path(work)
        env=os.environ | {'PATH':str(sdk)+os.pathsep+os.environ['PATH'],'LEAN_PATH':os.pathsep.join(map(str,(d,upper,lower)))}
        def run(*args,**kw):return subprocess.run(args,check=True,cwd=d,env=env,**kw)
        resolutions={}
        for n,r in parent.items():
            path=next(root/Path(*n.split('.')) for root in [upper,lower] if (root/Path(*n.split('.'))).with_suffix('.olean').is_file())
            assert sha(path.with_suffix('.lean'))==r['sourceSHA'],n
            for ext,h in r['facets'].items():assert sha(path.with_suffix(ext))==h,(n,ext)
            resolutions[path.with_suffix('.olean')]=n
        materialize(repo,here,d)
        for n,r in extra['leaves'].items():
            src=d/(n+'.lean')
            assert sha(src)==r['sourceSHA'],n
            run(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',src.name)
            assert sha(d/(n+'.olean'))==r['facets']['.olean'],n
            resolutions[d/(n+'.olean')]=n
            names=run(sdk/'lean','--deps',src.name,capture_output=True,text=True).stdout.splitlines()
            assert sorted(resolutions[Path(p)] for p in names if not Path(p).is_relative_to(sdk.parent))==r['direct'],n
        run(sdk/'leanchecker','MovedObjects')
        shutil.copyfile(here/'AuditObjects.lean',d/'AuditObjects.lean')
        assert run(sdk/'lean','-DwarningAsError=true','AuditObjects.lean',capture_output=True,text=True).stdout.strip()==extra['audit']
        run(sys.executable,here/'object-suffix.py',zstd,d/'suffix')
        for name,src in [('zstd',zstd),('suffix',d/'suffix')]:
            assert sha(src)==extra[name]['original']
            output=d/(name+'.clean')
            obs=run(sdk/'lean','--run','ProtectionCases.lean',src,output,capture_output=True,text=True).stdout.strip()
            assert obs==extra[name]['observed'] and sha(output)==extra[name]['clean'],name
            print(obs,flush=True)

if __name__=='__main__':main()
