"""Run both plain/force public constructors on all six pinned inputs."""
from argparse import ArgumentParser
from pathlib import Path
import hashlib
import json
import os
import subprocess
import tempfile

p=ArgumentParser(__doc__)
p.add_argument('--fixtures',required=True,type=Path,help='directory with cli-cached, lib-cached, cli/request, lib/request')
p.add_argument('--unversioned',required=True,type=Path,help='directory containing cached-consumer.so')
p.add_argument('--sdk',required=True,type=Path)
p.add_argument('--lib',required=True,type=Path)
a=p.parse_args()
pk=Path(__file__).resolve().parent
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
env=dict(os.environ,LEAN_PATH=str(a.lib.resolve()),PATH=str(a.sdk.resolve()/'bin')+os.pathsep+os.environ['PATH'])
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp);dot=d/'request';dot.write_bytes(b'.')
    for case in json.loads((pk/'results/public.json').read_text()):
        name,mode=case['case'],case['mode']
        unversioned=name=='unversioned'
        src=(a.unversioned/'cached-consumer.so' if unversioned else a.fixtures/(name+'-cached')).resolve()
        req=dot if unversioned else a.fixtures/name/'request'
        assert digest(src)==case['source'] and digest(req)==case['request']
        dst=d/(name+'-'+mode)
        subprocess.run([a.sdk.resolve()/'bin/lean','--run',pk/'PublicCase.lean',mode,src,req,'dst',dst],env=env,check=True)
        assert digest(dst)==case['output'] and digest(src)==case['source']
        dst.unlink()
        print(name,mode,case['output'],flush=True)
