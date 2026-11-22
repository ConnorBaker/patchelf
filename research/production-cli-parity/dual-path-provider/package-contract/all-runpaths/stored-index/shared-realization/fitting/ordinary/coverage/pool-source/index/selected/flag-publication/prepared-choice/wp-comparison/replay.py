"""Compare exact 6873 choice policies with the original retained flat product."""
from pathlib import Path
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
sdk,prefix=map(lambda p:Path(p).resolve(),sys.argv[1:])
frozen=json.loads(gzip.decompress((here.parent/'bindings.json.gz').read_bytes()))
parent=here.parents[2]/'moved-versions/after-clean/placement/native-70ce8a2c5/main.json.gz'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(parent)==frozen['parentLedgerSHA']
receipt=json.loads((here/'results.json').read_text())
modules=json.loads(gzip.decompress(parent.read_bytes()))['modules'] | frozen['changed']
for name,record in modules.items():
    path=prefix.joinpath(*name.split('.'))
    source=record.get('sourceSHA',record.get('source'))
    for ext,h in {'.lean':source,**record['facets']}.items():
        assert sha(path.with_suffix(ext))==h,(name,ext)
with tempfile.TemporaryDirectory(prefix='6873-choice-wp-') as temp:
    work=Path(temp)
    env=os.environ|{'LEAN_PATH':os.pathsep.join(map(str,(work,prefix))),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
    def run(*args,**kw):
        return subprocess.run(args,cwd=work,env=env,check=True,text=True,**kw)
    for name in ['Conditions','Direct','Logical','Generic','Channels']:
        src=name+'.lean'
        shutil.copyfile(here/src,work/src)
        assert sha(work/src)==receipt['local_sources'][name]['source']
        run(sdk/'lean','-DwarningAsError=true','-o',name+'.olean',src)
        assert sha(work/(name+'.olean'))==receipt['local_sources'][name]['public_facet']
    run(sdk/'lean','-DwarningAsError=true',here/'Axioms.lean')
    for name in ['Direct','Logical','Generic']:
        run(sdk/'leanchecker',name)
    for arg,expected in [('first',['try ordinary','some (Except.ok 3)']),
                         ('refuse',['try ordinary','try adaptive','some (Except.ok 7)']),
                         ('eager',['try ordinary','try adaptive','some (Except.ok 3)'])]:
        observed=run(sdk/'lean','--run',here/'Strictness.lean',arg,stdout=subprocess.PIPE,stderr=subprocess.STDOUT).stdout.splitlines()
        assert observed==expected,(arg,observed)
    run(sdk/'lean','--run',here/'Inventory.lean','Patchelf.CLI.Flags','Direct','Logical')
    inv=lambda name:set((work/(name+'.imports')).read_text().splitlines())
    flags=inv('Patchelf.CLI.Flags')
    assert ('Std.Do.Triple' in flags and inv('Direct')-flags=={'Direct'}
            and inv('Logical')-flags=={'Conditions','Logical'})
    print('Verified the two result encodings, all-payload policy, demand controls and import differences.')
