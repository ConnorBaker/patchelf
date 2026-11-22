"""Re-elaborate all research laws against an existing authenticated 70ce product prefix."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

repo,compiler,prefix,*sources=sys.argv[1:]
here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory(prefix='patchelf-compatibility-laws-') as tmp:
    stage=Path(tmp)
    env=dict(os.environ,LEAN_PATH=prefix+os.pathsep+tmp)
    modules=['Priority','OriginalPlacement','Least','Pipeline','Ordinary','OriginalCases','Audit']
    for name,generator in [('Priority','priority'),('OriginalPlacement','acquire'),('Pipeline','pipeline')]:
        subprocess.run([sys.executable,here/(generator+'.py'),repo,stage/(name+'.lean')],check=True)
    for name in modules:
        src=stage/(name+'.lean')
        if not src.is_file():shutil.copy2(here/src.name,src)
        cp=subprocess.run([compiler,'-DwarningAsError=true','-DmaxHeartbeats=200000',
                           '-o',name+'.olean',src.name],cwd=stage,env=env,capture_output=True,text=True)
        if cp.returncode:
            print(cp.stdout+cp.stderr,file=sys.stderr);cp.check_returncode()
        if name=='Audit':print('audited declarations',len(cp.stdout.splitlines()))
        elif cp.stdout:print(cp.stdout,end='')
    for src in sources:
        q=subprocess.run([compiler,'-DwarningAsError=true','--run','OriginalCases.lean',str(Path(src).resolve())],
                         env=env,cwd=stage,capture_output=True,text=True,check=True)
        print(json.dumps(dict(source=str(src),original=q.stdout.strip())))
