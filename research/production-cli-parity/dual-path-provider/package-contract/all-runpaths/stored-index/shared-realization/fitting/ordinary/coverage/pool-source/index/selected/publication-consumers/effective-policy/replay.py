"""Run the three library contexts and the real selected Lean role projection without a product build."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
repo,lean,prefix,original,editor,provider=sys.argv[1:]
pin='fb475a1bd08db9f3e5b5492d2f0775c9398e3bf8'
parent='research/production-cli-parity/dual-path-provider'
with tempfile.TemporaryDirectory(prefix='patchelf-role-policy-') as tmp:
    d=Path(tmp);f=d/'inputs';f.mkdir()
    kernel=dict(os.environ,LEAN_PATH=str(d)+os.pathsep+prefix)
    native=subprocess.check_output([sys.executable,here/'native.py',original,editor,provider,f],text=True)
    for name,path in [('Selected','normalize/selector/Selected.lean'),('Runtime','package-contract/retag/Runtime.lean')]:
        (d/(name+'.lean')).write_bytes(subprocess.check_output(['git','-C',repo,'show',pin+':'+parent+'/'+path]))
    audits={}
    for name in ('Selected','Runtime','ProviderPolicy','Cases'):
        if (here/(name+'.lean')).is_file():shutil.copyfile(here/(name+'.lean'),d/(name+'.lean'))
        audits[name]=subprocess.check_output([lean,'-DwarningAsError=true','-DmaxHeartbeats=200000','-o',name+'.olean',name+'.lean'],
                    env=kernel,cwd=d,text=True).splitlines()
    observations={}
    for n in ['40','43']:
        for base,variants in [('actual',['actual','redundant-now-cleared','all-eager-markers-cleared','NODEFLIB']),
                              ('original',['actual','redundant-now-cleared'])]:
            for v in variants:
                observations[f'{n}-{base}-to-{v}']=subprocess.check_output(
                    [lean,'-DwarningAsError=true','--run','Cases.lean',f/(n+'-'+base),f/(n+'-'+v),v],
                    env=kernel,cwd=d,text=True).strip()
    print(json.dumps(dict(native=json.loads(native),kernels=audits,readings=observations),sort_keys=True,indent=2))
