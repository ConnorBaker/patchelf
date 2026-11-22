"""Use the verified 2038804be product module root and Lean 4.29.1 on PATH."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
repo=Path(subprocess.check_output(['git','rev-parse','--show-toplevel'],cwd=here,text=True).strip())
lower,original,emitted=map(Path.resolve,map(Path,sys.argv[1:]))
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
expected=json.loads((here/'bindings.json').read_text())
with tempfile.TemporaryDirectory(prefix='coupled-version-') as temp:
    top=Path(temp)
    for name,(rev,source) in json.loads((here/'sources.json').read_text()).items():
        target=top/(name+'.lean')
        target.write_bytes(subprocess.check_output(['git','show',rev+':'+source],cwd=repo))
        delta=here/(name+'.patch')
        if delta.exists():
            subprocess.run(['patch','--quiet',str(target),str(delta)],cwd=top,check=True)
    for name in ['OriginalVersion','VersionCases']:
        shutil.copyfile(here/(name+'.lean'),top/(name+'.lean'))
    env=dict(os.environ,LEAN_PATH=f'{top}:{lower}')
    for name,entry in expected.items():
        src=lower/(name.replace('.','/')+'.lean')
        if src.is_file():
            assert sha(src)==entry['source'] and sha(src.with_suffix('.olean'))==entry['interface'], name
    for name in ['CoupledVersion','NoVersym','NoVersionRoles','PolicyAbsent','OriginalVersion']:
        src=top/(name+'.lean');assert sha(src)==expected[name]['source']
        subprocess.run(['lean','-DwarningAsError=true','-o',name+'.olean',src.name],cwd=top,env=env,check=True)
        assert sha(src.with_suffix('.olean'))==expected[name]['interface']
    subprocess.run(['leanchecker','OriginalVersion'],cwd=top,env=env,check=True)
    subprocess.run([sys.executable,here/'control.py',original,top/'versioned'],check=True)
    outcomes=[]
    for a,b in [(original,emitted),(top/'versioned',top/'versioned')]:
        outcomes.append(subprocess.check_output(['lean','--run','VersionCases.lean',a,b],cwd=top,env=env,text=True).strip())
    assert outcomes==(here/'cases.log').read_text().splitlines()
    print(*outcomes,sep='\n')
