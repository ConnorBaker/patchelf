"""Recreate the independently loader-tested two placements on system zlib."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
args = argparse.ArgumentParser()
for k in ('tool','sdk','work','proof-work','library'):
    args.add_argument('--'+k,type=Path,required=True)
a=args.parse_args();here=Path(__file__).resolve().parent
work=a.work.resolve();work.mkdir(parents=True,exist_ok=False)
src=a.library.resolve();tool=a.tool.resolve()
proof=a.proof_work.resolve();env=dict(os.environ,LEAN_PATH=str(proof/'imports'))
receipts=json.loads((here/'evidence.json').read_text())
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
for label,inputfile,request in [('with-path',src,'/unused/dir:$ORIGIN/lib'),('trimmed',work/'with-path','$ORIGIN/lib')]:
    assert digest(inputfile)==receipts[label]['input']
    subprocess.run([tool,'--set-rpath',request,'--output',work/label,inputfile],check=True)
    assert digest(work/label)==receipts[label]['output']
cmd=[a.sdk.resolve()/'bin/lean','-j1','-DwarningAsError=true','--run']
log=subprocess.check_output(cmd+[proof/'source/PlaceFiles.lean',work/'with-path',work/'trimmed','$ORIGIN/lib'],cwd=proof/'source',env=env,text=True)
assert log==(here/'public.log').read_text()
shutil.copy2(here/'MixedWrite.lean',work/'MixedWrite.lean')
subprocess.run(cmd+[work/'MixedWrite.lean',work/'with-path',work/'stored'],cwd=work,env=env,check=True)
got={n:json.loads(subprocess.check_output(['python3',here/'loader.py',work/n])) for n in ['with-path','trimmed','stored']}
assert got==json.loads((here/'loader.json').read_text())
print(log,end='');print(json.dumps(got))
