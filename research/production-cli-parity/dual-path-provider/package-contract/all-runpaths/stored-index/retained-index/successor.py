"""Exercise four independent retained-resource selections on each original."""
from pathlib import Path
import hashlib
import json
import os
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
sys.dont_write_bytecode=True
from fixtures import fixtures
here=Path(__file__).resolve().parent
sdk,*tiers=map(lambda s: Path(s).resolve(),sys.argv[1:])
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,tiers)))
for m,binding in json.loads((here/'successor-bindings.json').read_text()).items():
    source=next(t/(m+'.lean') for t in tiers if (t/(m+'.lean')).exists())
    assert [hashlib.sha256(source.with_suffix(e).read_bytes()).hexdigest() for e in ('.lean','.olean')]==binding,m
with TemporaryDirectory(prefix='retained-index-successor-') as td:
    work=Path(td)
    fixtures(work)
    recorded=json.loads((here/'outputs.json').read_text())
    text=subprocess.check_output([sdk/'lean','-DwarningAsError=true','--run',here/'Repaired.lean','valid','partial','split'],
                                 cwd=work,env=env,text=True)
    assert text==(here/'repaired.log').read_text()
    mapping={'valid.none':'valid.selected','valid.low':'valid.later','valid.high':'valid.selected',
             'partial.none':'partial.later','partial.low':'partial.later'}
    for f in ['valid','partial','split']:
        for enroll in ['none','low','high','both']:
            name=f+'.'+enroll
            if f=='split' and enroll!='both':
                code=328 if enroll=='low' else 73
                expected=bytearray((work/f).read_bytes())
                struct.pack_into('<Q',expected,64944,code)
                assert (work/name).read_bytes()==expected,name
            elif name in mapping:
                assert hashlib.sha256((work/name).read_bytes()).hexdigest()==recorded[mapping[name]],name
            else:
                assert not (work/name).exists(),name
    print(text,end='')
