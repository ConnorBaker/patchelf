"""Compare each single-range qualifier with the ordinary 2e1 converter."""
import argparse, hashlib, json, os, subprocess
from pathlib import Path

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser(__doc__)
for key in ('sdk', 'bound', 'replay', 'editor', 'cli', 'lib', 'requests', 'out'):
    p.add_argument('--' + key, type=Path, required=True)
args = p.parse_args()
def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
expected = json.loads((here/'finite.json').read_text())
assert digest(args.editor) == expected['editor']
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(x.resolve()) for x in (args.replay,args.bound)))
for row in expected['cases']:
    name = row['target']
    src = getattr(args,name).resolve()
    request = args.requests.resolve()/(name+'.request')
    assert digest(src) == row['input'] and digest(request) == row['text']
    t = request.read_text()
    model, actual = out/(name+'.projected'), out/(name+'.normal')
    subprocess.run([args.sdk.resolve()/'bin/lean','-j1','-DwarningAsError=true','--run','Probe.lean',
                    src,request,*map(str,row['geometry']),model],check=True,env=env,cwd=args.replay.resolve())
    subprocess.run([args.editor.resolve(),'--set-rpath',t,'--output',actual,src],check=True)
    assert digest(model) == digest(actual) == row['result']
    print(name,digest(actual))
