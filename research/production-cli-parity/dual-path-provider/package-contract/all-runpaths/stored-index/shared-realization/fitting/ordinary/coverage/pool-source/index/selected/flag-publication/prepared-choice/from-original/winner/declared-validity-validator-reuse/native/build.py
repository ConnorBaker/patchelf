"""Build only the selected validator's dependency closure and a matched driver."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

p = argparse.ArgumentParser()
for name in ['repository', 'ledger', 'sdk-bin', 'out']:
    p.add_argument('--'+name, type=Path, required=True)
a = p.parse_args()
repo, ledger, sdk, out = [x.resolve() for x in [a.repository,a.ledger,a.sdk_bin,a.out]]
out.mkdir(exist_ok=False)
here = Path(__file__).resolve().parent
manifest = json.load(gzip.open(ledger)); mods = manifest['modules']; frozen = manifest['source']
assert frozen == '599b3eb9f277862141b622ebf01ae853291d749c'
sha = lambda file: hashlib.sha256(file.read_bytes()).hexdigest()
env = {**os.environ, 'PATH': str(sdk)+os.pathsep+os.environ['PATH']}
assert sha(sdk/'lean')==manifest['sdk']['lean'] and sha(sdk/'lake')==manifest['sdk']['lake']
closure = set()

def materialize(n):
    if n in closure: return
    closure.add(n)
    for child in mods[n]['direct']: materialize(child)
    path=Path(mods[n]['source'])
    dst=out/path;dst.parent.mkdir(parents=True,exist_ok=True)
    dst.write_bytes(subprocess.check_output(['git','show',f'{frozen}:lean/{path}'],cwd=repo))
    assert sha(dst)==mods[n]['sourceSHA']

materialize('Patchelf.Elf.Validate')
assert len(closure)==13
(out/'lakefile.lean').write_text('import Lake\nopen Lake DSL\npackage patchelf\nlean_lib Patchelf\nlean_exe elfValidityBench where\n  root := `Driver\n')
shutil.copy(here/'Driver.lean',out)
def stage(label):
    with (out/(label+'.log')).open('w') as log:
        subprocess.run([sdk/'lake','-v','build','elfValidityBench'],cwd=out,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
    ir=out/'.lake/build/ir'; facts={}
    for n in sorted(closure):
        path=Path(*n.split('.')); c=ir/path.with_suffix('.c')
        obj=ir/path.with_suffix('.c.o.export')
        facts[n]={'c':sha(c),'object':sha(obj)}
        if label=='prior' or n!='Patchelf.Elf.Validate':
            assert facts[n]['c']==mods[n]['generatedC'], n
            assert facts[n]['object']==manifest['objects']['.lake/build/ir/'+str(path)+'.c.o.export'], n
    exe=out/'.lake/build/bin/elfValidityBench'
    shutil.copy2(exe,out/label)
    facts['Driver']={'c':sha(ir/'Driver.c'),'object':sha(ir/'Driver.c.o.export'),'binary':sha(exe)}
    return facts
prior=stage('prior')
subprocess.run(['patch','-p2','--fuzz=0','-i',str(here.parent/'parsed-layout.patch')],cwd=out,check=True)
parsed=stage('parsed')
assert prior['Driver']['c']==parsed['Driver']['c'] and prior['Driver']['object']==parsed['Driver']['object']
assert parsed['Patchelf.Elf.Validate']['c']=='4673e9568d59c7bcf8834bbd1e1b3471e13585fa0d6f0809fae4d0f6a9bcd235'
(out/'bindings.json').write_text(json.dumps({'source':frozen,'sdk':manifest['sdk'],'modules':len(closure),'prior':prior,'parsed':parsed},indent=2)+'\n')
