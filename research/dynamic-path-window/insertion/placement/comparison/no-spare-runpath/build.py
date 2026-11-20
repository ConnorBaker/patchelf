"""Build the seven additions over the source-consistent 313 and strong symbol parents."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def load(p):
    return json.loads(p.read_text())

parser = argparse.ArgumentParser(description=__doc__)
for k in ('bundle','public-build','symbol-build','out','lake','mathlib'):
    parser.add_argument('--'+k,type=Path,required=True)
a={k:v.resolve() for k,v in vars(parser.parse_args()).items()}
here=Path(__file__).resolve().parent
symbol=here.parent/'runtime-symbol-runpath-choice'
pin=load(here/'sources.json')
assert digest(a['bundle']/'manifest.json')==pin['bundle']
parent=load(a['bundle']/'manifest.json')
strong=load(symbol/'build.json')
env={k:v for k,v in os.environ.items() if k in ('PATH','HOME','LANG','LC_ALL','TMPDIR','ELAN_HOME')}
version=subprocess.check_output([a['lake'],'env','lean','--version'],cwd=a['mathlib'],env=env,text=True)
assert parent['lean_commit'] in version and parent['lean_version'] in version
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=a['mathlib'],env=env,text=True).strip()==parent['mathlib_commit']
def accepted(build):
    data=load(build/'result.json')
    assert data['status']=='pass'
    return data['sources'] if 'sources' in data else data['modules']
a['out'].mkdir(parents=True,exist_ok=False)
imports=a['out']/'imports';imports.mkdir()
entries={}
parents=[(parent['modules'],accepted(a['public_build']),a['public_build']/'olean','sha256'),
         (strong['membership'],accepted(a['symbol_build']),a['symbol_build']/'imports','source')]
for index,(spec,records,objects,field) in enumerate(parents):
    assert set(spec)==set(records)
    for n,m in spec.items():
        source=m[field]
        if index==0:
            assert digest(a['bundle']/m['file'])==source
        record=records[n]
        assert record['source_sha256']==source
        obj=objects/(n+'.olean')
        artifact=digest(obj)
        assert artifact==record['artifact_sha256']
        row=dict(source_sha256=source,artifact_sha256=artifact)
        if n in entries:
            assert entries[n]==row,n
        else:
            shutil.copyfile(obj,imports/obj.name)
        entries[n]=row
for n in ['RunpathChoice','SymbolChoiceStages','RuntimeSymbolSelection','SectionSymbolNames']:
    assert entries[n]['source_sha256']==pin['shared'][n]
compiler=here.parent/'trailing-path-removal/compile-leaf.py'
assert digest(compiler)==pin['compiler']
fresh={}
for n,sha in pin['leaves'].items():
    f=here/'sources'/(n+'.lean')
    assert n not in entries and digest(f)==sha,n
    reply=subprocess.check_output([sys.executable,compiler,a['out'],n,f,a['lake'],a['mathlib']],env=env,text=True)
    row=json.loads(reply);assert row['status']=='pass'
    fresh[n]=dict(source_sha256=sha,artifact_sha256=digest(imports/(n+'.olean')),owned=row['owned'])
(a['out']/'result.json').write_text(json.dumps(dict(status='pass',parents=len(entries),fresh=fresh),indent=2)+'\n')
print(imports)
