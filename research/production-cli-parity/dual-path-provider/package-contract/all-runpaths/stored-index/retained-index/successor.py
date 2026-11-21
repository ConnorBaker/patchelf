"""Exercise four independent retained-resource selections on each original."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
from tempfile import TemporaryDirectory
sys.dont_write_bytecode=True
from fixtures import fixtures
here=Path(__file__).resolve().parent
sdk,*tiers=map(lambda s: Path(s).resolve(),sys.argv[1:])
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,tiers)))
with TemporaryDirectory(prefix='retained-index-successor-') as td:
    work=Path(td)
    fixtures(work)
    recorded=json.loads((here/'outputs.json').read_text())
    text=subprocess.check_output([sdk/'lean','-DwarningAsError=true','--run',here/'Repaired.lean','valid','partial'],
                                 cwd=work,env=env,text=True)
    assert text==(here/'repaired.log').read_text()
    mapping={'valid.none':'valid.selected','valid.low':'valid.later','valid.high':'valid.selected',
             'partial.none':'partial.later','partial.low':'partial.later'}
    for f in ['valid','partial']:
        for enroll in ['none','low','high','both']:
            name=f+'.'+enroll
            if name in mapping:
                assert hashlib.sha256((work/name).read_bytes()).hexdigest()==recorded[mapping[name]],name
            else:
                assert not (work/name).exists(),name
    print(text,end='')
