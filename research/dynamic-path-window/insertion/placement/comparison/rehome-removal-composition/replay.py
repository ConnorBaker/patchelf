"""Check source qualification and normal end-to-end calls on the two independent requests."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
parser=argparse.ArgumentParser(description=__doc__)
for key in ('source','imports','lake','mathlib','out'):
    parser.add_argument('--'+key,type=Path,required=True)
a={k:v.resolve() for k,v in vars(parser.parse_args()).items()}
here=Path(__file__).resolve().parent
a['out'].mkdir(parents=True,exist_ok=False)
env={k:v for k,v in os.environ.items() if k in ('PATH','HOME','LANG','LC_ALL','ELAN_HOME','TMPDIR')}
env['LEAN_PATH']=str(a['imports'])
def run(cli,*args):
    r=subprocess.run([a['lake'],'env','lean','--run',cli,*args],cwd=a['mathlib'],env=env,capture_output=True,text=True,timeout=180)
    assert r.returncode==0 and 'warning:' not in r.stdout+r.stderr,r
    return r.stdout.strip()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def view(p):return run(here.parent/'runtime-symbol-runpath-choice/SymbolRunpathMain.lean','read',p)
before=a['source']
assert sha(before)=='a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635'
initial=view(before)
cases=[]
for txt,mid,end in [('shared','92e89542b0aed9cd2b74f48fcc56fc869f3bff84ee2f5eddcf4fed5e025c1795','e4feaf595d18a2e4c2af294effdea173d04bfd4d243e0303294a025bd33954dd'),('xxxxxxxx','e59f6384db71a7c26102e274717a01dbae947fb0f36c9cc1dc2312301bcb3653','da76c11143a5ab9e5b768760689cc19b2a455b4f6ad8c28e3861cf20eac62aa2')]:
    m=a['out']/(txt+'.some');d=a['out']/(txt+'.none')
    label=run(here/'sources/RehomeCompositionMain.lean',before,txt,m,d)
    assert sha(m)==mid and sha(d)==end and view(d)==initial
    cases.append(dict(request=txt,source=sha(before),middle=mid,removed=end,policy=label,source_discover=True,meaning_restored=True))
print(json.dumps({'cases':cases},indent=2))
