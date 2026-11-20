"""Check the ordinary-output proof against its frozen 9e imports."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

ap = argparse.ArgumentParser(description=__doc__)
for arg in ('sdk','product','out'):
    ap.add_argument('--'+arg,type=Path,required=True)
ap.add_argument('--imports',type=Path,nargs='+',required=True)
ap.add_argument('--case',nargs=2,action='append',default=[],metavar=('ORIGINAL','REQUEST'))
ap.add_argument('--packet',type=Path,help='Endpoint packet containing roots.json and imports.json')
a=ap.parse_args()
here=a.packet.resolve() if a.packet else Path(__file__).resolve().parent
roots=json.loads((here/'roots.json').read_text()) if a.packet else ['FittingOuter','FittingOrdinary','OrdinaryCases']
out=a.out.resolve()
out.mkdir(exist_ok=False)
sdk=a.sdk.resolve()
product=a.product.resolve()
build=product/'.lake/build/lib/lean'
paths=[out,*[p.resolve() for p in a.imports],build,product/'.lake/packages/Cli/.lake/build/lib/lean']
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),PATH=str(sdk/'bin')+os.pathsep+os.environ['PATH'])
def run(args):
    return subprocess.run(args,cwd=out,env=env,text=True,capture_output=True,check=True)
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
report={'sdk':run(['lean','--version']).stdout.strip(),'product':run(['git','-C',product,'rev-parse','HEAD']).stdout.strip(),'research':{},'cases':[]}
assert 'version 4.29.1' in report['sdk']
assert report['product']=='9e5495de182db9f7df58538016358a496d88cf9d'
pins=json.loads((here/'imports.json').read_text())
for name in roots:
    src=out/(name+'.lean')
    shutil.copyfile(here/src.name,src)
    deps={}
    for raw in run(['lean','--deps',src.name]).stdout.splitlines():
        f=Path(raw).resolve()
        if f.is_relative_to(sdk/'lib/lean'):
            continue
        module=f.stem
        deps[module]=digest(f)
        if module in pins:
            assert deps[module]==pins[module],(module,deps[module])
        else:
            assert module in report['research'] and deps[module]==report['research'][module]['olean']
    obj=src.with_suffix('.olean')
    compiled=run(['lean','-j1','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',obj.name,src.name])
    checked=run(['leanchecker','--verbose',name])
    report['research'][name]=dict(source=digest(src),olean=digest(obj),imports=deps,
        lines=len(src.read_bytes().splitlines()),compiler=compiled.stdout,kernel=checked.stdout+checked.stderr)
for file,req in a.case:
    original,request=Path(file).resolve(),Path(req).resolve()
    case=run(['lean','--run',roots[-1]+'.lean',original,request])
    report['cases'].append(dict(input=digest(original),request=digest(request),result=case.stdout))
(out/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
