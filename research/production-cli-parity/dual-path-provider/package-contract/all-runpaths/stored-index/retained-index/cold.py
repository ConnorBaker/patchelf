"""Run the retained-index comparison from Git and the 4.29.1 SDK."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
here=Path(__file__).resolve().parent
package=here.parent.parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(package))
from product import product

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument("sdk",type=Path)
ap.add_argument("--successor",type=str,help="also test this checked successor commit")
args=ap.parse_args()
sdk=args.sdk.resolve()
repo=Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
def blob(pin,name):
    return subprocess.check_output(['git','-C',repo,'show',f'{pin}:{name}'])
with TemporaryDirectory(prefix='retained-index-sources-') as td:
    top=Path(td)
    lower=top/'lower'
    env=dict(os.environ,PATH=str(sdk)+os.pathsep+os.environ['PATH'],LEAN_PATH=str(lower))
    product(repo,sdk,lower,json.loads((package/'bindings.json').read_text()),True,env)
    upper=top/'upper'
    upper.mkdir()
    env['LEAN_PATH']=str(upper)+os.pathsep+str(lower)
    base=package.parent.parent.relative_to(repo)
    for name in ['Selected','Runtime','Qualify','Election','Decode','SourceAction','Package']:
        if name in ['Selected','Runtime','Qualify']:
            rel=base/('normalize/selector' if name=='Selected' else 'package-contract/retag')
        else: rel=package.relative_to(repo)
        f=name+'.lean'
        (upper/f).write_bytes(blob('29ab65ee9',rel/f))
        subprocess.run([sdk/'lean','-DwarningAsError=true','-o',name+'.olean',f],cwd=upper,env=env,check=True)
    subprocess.run([sys.executable,here/'replay.py',sdk,upper,lower],check=True)
    if args.successor:
        follow=top/'successor'
        follow.mkdir()
        env['LEAN_PATH']=os.pathsep.join(map(str,[follow,upper,lower]))
        names=['Selected','Runtime','Qualify','Election','Decode','SourceAction','Package']
        for name in names:
            (follow/(name+'.lean')).write_bytes((upper/(name+'.lean')).read_bytes())
        patch=package/'independent-readers/two-indices.patch'
        subprocess.run(['patch','-s','-p1','-i',patch],cwd=follow,check=True)
        for name in names:
            subprocess.run([sdk/'lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],cwd=follow,env=env,check=True)
        for name in ['RowEdit','Stored']:
            f=name+'.lean'
            (follow/f).write_bytes(blob(args.successor,here.parent.relative_to(repo)/f))
            subprocess.run([sdk/'lean','-DwarningAsError=true','-o',name+'.olean',f],cwd=follow,env=env,check=True)
        subprocess.run([sys.executable,here/'successor.py',sdk,follow,upper,lower],check=True)
