"""Compare old and stable policies, then reapply using only their actual output bytes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
parser=argparse.ArgumentParser(description=__doc__)
for key in ('inputs','imports','lake','mathlib','out'):
    parser.add_argument('--'+key,type=Path,required=True)
a={k:v.resolve() for k,v in vars(parser.parse_args()).items()}
here=Path(__file__).resolve().parent
control=json.loads((here.parent/'independent-removal/controls.json').read_text())
a['out'].mkdir(parents=True,exist_ok=False)
env={k:v for k,v in os.environ.items() if k in ('PATH','HOME','LANG','LC_ALL','ELAN_HOME','TMPDIR')}
env['LEAN_PATH']=str(a['imports'])
def invoke(src,dst,ok=True):
    r=subprocess.run([a['lake'],'env','lean','--run',here/'sources/StableRemovalMain.lean',src,dst],cwd=a['mathlib'],env=env,capture_output=True,text=True,timeout=180)
    assert (r.returncode==0)==ok and 'warning:' not in r.stdout+r.stderr,r
    return (r.stdout if ok else r.stderr).strip()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
results=[]
for i,case in enumerate(control['cases']):
    src=a['inputs']/f'case-{i}.elf'
    dst=a['out']/f'removed-{i}.elf'
    twice=a['out']/f'twice-{i}.elf'
    assert sha(src)==case['source']
    changed=invoke(src,dst)
    identity=invoke(dst,twice)
    assert sha(dst)==case['output'] and dst.read_bytes()==twice.read_bytes()
    results.append(dict(source=sha(src),target=sha(dst),twice=sha(twice),first=changed,second=identity))
bad=a['out']/'malformed';bad.write_bytes(b'bad')
sentinel=a['out']/'sentinel';sentinel.write_bytes(b'unchanged')
msg=invoke(bad,sentinel,False)
assert sentinel.read_bytes()==b'unchanged'
print(json.dumps(dict(cases=results,malformed=msg),indent=2))
