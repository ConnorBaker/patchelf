"""Check the stop-field change against the 859bb1fe1 Main and FileResult tier."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import tempfile
import sys

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
def gz(p):return json.load(gzip.open(p))
def actual(sdk,parent,new,fixtures):
    def app(path,args,expect=True):
        env=os.environ|{'LEAN_PATH':str(path),'PATH':str(sdk)+':'+os.environ['PATH']}
        for k in ['LD_AUDIT','LD_PRELOAD','LD_LIBRARY_PATH','PATCHELF_DEBUG']:env.pop(k,None)
        r=sp.run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000',*args],cwd=path,env=env,capture_output=True,text=True)
        if expect and r.returncode:raise RuntimeError((r.returncode,r.stdout,r.stderr))
        return [r.returncode,r.stdout.strip().splitlines(),r.stderr.strip().splitlines()]
    out={}
    for cut in [192,200,208]:
        for flag in [0,2,6]:
            n=f'cut{cut}-{flag}';source=fixtures/n;b=source.read_bytes()
            row={'source':hashlib.sha256(b).hexdigest()}
            for label,lib in [('before',parent),('after',new)]:
                dest=fixtures/(n+'.'+label);dest.write_bytes(b'sentinel')
                status=app(lib,['--run',HERE/'Run.lean',source,dest],False)
                emitted=dest.read_bytes()
                assert status[0] in [0,1] and (status[0]==0)==(len(emitted)==len(b)),n
                if status[0]:assert emitted==b'sentinel'
                row[label]={'command':status,'sha':hashlib.sha256(emitted).hexdigest(),
                            'changes':[(i,x,y) for i,(x,y) in enumerate(zip(b,emitted)) if x!=y] if not status[0] else None,
                            'source-stages':app(lib,['--run',HERE.parent/'Admission.lean',source])[1]}
            out[n]=row
    return {'nine':out,'retained':app(new,['--run',HERE/'Retained.lean',fixtures/'cut200-6'])[1]}

def parentgraph():
    named=HERE.parents[1]
    return (gz(named/'bindings.json.gz')['roster']|gz(named.parent/'fresh-roles/named.json.gz')['modules']|
            gz(named/'file-result/verified.json.gz')['graph']|gz(HERE.parent/'verified.json.gz')['changed'])

def replay(sdk,parent,work):
    source=parentgraph()
    b=work/'fixtures';b.mkdir();runpy.run_path(str(HERE/'measure.py'))['fixtures'](b)
    new=work/'new';new.mkdir()
    ver=sp.check_output(['git','show','8d616f014:version'],cwd=HERE)
    changes=runpy.run_path(str(HERE/'rebind.py'))['bind'](parent,new,sdk,source,ver)
    assert changes==gz(HERE/'bindings.json.gz')
    env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(new)}
    sp.run([sdk/'leanchecker','--fresh','FileResult'],cwd=new,env=env,check=True)
    audit=sp.check_output([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000',HERE.parent/'Audit.lean'],cwd=new,env=env,text=True)
    assert 'standard axioms: 180' in audit
    a=actual(sdk,parent,new,b)
    # JSON gives each changed byte a three-element array.
    assert json.loads(json.dumps(a))==gz(HERE/'actual.json.gz')
    print(a['nine']['cut200-6']['after'])

if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__);args.add_argument('sdk',type=Path);args.add_argument('parent',type=Path)
    a=args.parse_args()
    with tempfile.TemporaryDirectory(prefix='terminal-path-acquisition-') as temp:
        replay(a.sdk.resolve(),a.parent.resolve(),Path(temp))
