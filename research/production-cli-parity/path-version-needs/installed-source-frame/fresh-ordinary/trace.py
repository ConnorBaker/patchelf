#!/usr/bin/env python3
"""Compare the actual ordinary byte action, preferred candidate and native publication."""
import argparse,hashlib,json,os,subprocess
from pathlib import Path
ap=argparse.ArgumentParser()
for arg in ['sdk','product','editor','cli','lib','out']:
    ap.add_argument('--'+arg,type=Path,required=True)
a=ap.parse_args()
here=Path(__file__).resolve().parent
out=a.out.resolve();out.mkdir(exist_ok=False)
p=a.product.resolve();exe=a.editor.resolve();sdk=a.sdk.resolve()
env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(x) for x in [p/'.lake/build/lib/lean',p/'.lake/packages/Cli/.lake/build/lib/lean']))
def sha(p):
    return hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
def run(cmd):
    r=subprocess.run(cmd,cwd=out,env=env,capture_output=True,text=True,check=True)
    return r.stdout
results={'editor':sha(exe),'source':run(['git','-C',p,'rev-parse','HEAD']).strip(),'cases':{}}
for k,f,pin in [('cli',a.cli.resolve(),'099b6b11e5063e0dedf60106a73ce6267634182cbf6b41d888d660c07f4adb1d'),('lib',a.lib.resolve(),'e27c051675a415c142ea2fe83153350691d41c45a8dd17a8663da5b44341e690')]:
    assert sha(f)==pin
    request=here/'requests'/f'{k}.request'
    dest=out/f'{k}.ordinary'
    run([exe,'--set-rpath',request.read_text(),'--output',dest,f])
    pure=run([sdk/'bin/lean','--run',here/'controls/Pure.lean',f,request,out/f'{k}.pure'])
    stages=run([sdk/'bin/lean','--run',here/'controls/Fit.lean',f,request,dest])
    assert 'preferred=ok identicalCheap=true' in stages and 'allRoles=true policies=true reloc=ok objects=true versions=ok' in stages
    variants=[dest,Path(str(dest)+'.cheap'),Path(str(dest)+'.preferred'),out/f'{k}.pure']
    hashes=[sha(x) for x in variants]; assert len(set(hashes))==1
    assert sha(f)==pin
    results['cases'][k]=dict(original=pin,request=sha(request),out=hashes[0],bytes=dest.stat().st_size,pure=pure,trace=stages)
(out/'trace.json').write_text(json.dumps(results,indent=2)+'\n')
