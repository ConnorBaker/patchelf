"""Recompile exact b61 function bodies using supplied release SDK binaries."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

p=argparse.ArgumentParser(description=__doc__)
for arg in ['repo','sdk29','sdk36','sdk37']:
    p.add_argument('--'+arg,required=True,type=Path)
a=p.parse_args()
here=Path(__file__).resolve().parent
results={}
with tempfile.TemporaryDirectory(prefix='foreign-fitting-vcgen-') as tmp:
    for ver,sdk in [('4.29.1',a.sdk29),('4.36.0-rc2',a.sdk36),('4.37.0-rc1',a.sdk37)]:
        sdk=sdk.resolve();w=Path(tmp)/ver;w.mkdir()
        env=dict(os.environ,LEAN_PATH=str(w),PATH=f"{sdk}:{os.environ['PATH']}")
        def run(*args,check=True):
            return subprocess.run(args,cwd=w,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=check)
        def compile(n):
            return run('lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean').stdout
        rv=run('lean','--version').stdout.strip(); assert ver in rv
        run(sys.executable,here/'extract.py',a.repo.resolve(),w)
        for f in ['ABI','Boundary','Tree']:
            shutil.copy2(here/(f+'.lean'),w/(f+'.lean'))
        for n in ['ABI','Selected','Fitting','Boundary']:compile(n)
        run('leanchecker','Boundary')
        t=run('lean','Tree.lean').stdout
        results[ver]={'compiler':rv,'lets':t}
        for jp in ([False,True] if ver!='4.36.0-rc2' else [False]):
            old=ver=='4.29.1'
            src=(here/('OldSpec.lean' if old else 'Spec.lean')).read_text()
            if not jp:src=src.replace(' +jp','')
            (w/'Spec.lean').write_text(src)
            if old:
                attempt=run('lean','Spec.lean',check=False);log=attempt.stdout
                assert attempt.returncode and 'WPMonad ?vc' in log
            else:
                log=compile('Spec');run('leanchecker','Spec')
            goals=[line for line in log.splitlines() if line.startswith('⊢ ')]
            assert sum(x.startswith('⊢ Q ') for x in goals)==(1 if jp else 2)
            if not old:assert goals.count('⊢ E reason')==1
            results[ver][str(jp)]={'goals':goals,'olean_bytes':None if old else (w/'Spec.olean').stat().st_size}
print(json.dumps(results,ensure_ascii=False,indent=2))
