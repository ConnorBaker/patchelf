"""Run the certified three-way command, compare actual source and output interpretations."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for name in ['lake','mathlib','imports','bundle','symbol-package','out']:
    parser.add_argument('--'+name, required=True, type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
a = {k: v.resolve() for k,v in vars(args).items()}
a['out'].mkdir(parents=True, exist_ok=False)
env = {k:v for k,v in os.environ.items() if k in ['PATH','HOME','LANG','LC_ALL','ELAN_HOME','TMPDIR']}
env['LEAN_PATH'] = str(a['imports'])
def run(cli, *argv, ok=True):
    r = subprocess.run([a['lake'],'env','lean','-DmaxHeartbeats=200000','--run',cli,*map(str,argv)],
                       cwd=a['mathlib'], env=env, text=True, capture_output=True, timeout=180)
    assert (r.returncode == 0) == ok and 'warning:' not in r.stdout+r.stderr, r
    return (r.stdout if ok else r.stderr).strip()
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def observed(p):
    text = run(a['symbol_package']/'SymbolRunpathMain.lean','read',p)
    return ast.literal_eval(text.replace('true','True').replace('false','False'))

apt = here.parent/'runtime-newtext/fixtures/apt.elf'
tight = a['bundle']/'original-no-spare.elf'
assert sha(tight)=='a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635'
assert sha(apt)=='83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01'
cases = [(apt,'libc.so.6','stored','1b8bd6dd0910e630c355ab5125dbda987917decc40e411be2e36c0d2a211f1bf'),
         (apt,'$ORIGIN/lib','fresh','a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886'),
         (tight,'xxxxxxxx','rehome','e59f6384db71a7c26102e274717a01dbae947fb0f36c9cc1dc2312301bcb3653'),
         (tight,'shared','rehome','92e89542b0aed9cd2b74f48fcc56fc869f3bff84ee2f5eddcf4fed5e025c1795')]
results=[]
origins={p:observed(p) for p in (apt,tight)}
for i,(src,text,policy,expected) in enumerate(cases):
    raw=sha(src); output=a['out']/f'case-{i}.elf'
    label=run(here/'sources/RehomeChoiceMain.lean',src,output,text)
    assert label.endswith('.'+policy) or label=='rehome watch=130944/64', label
    assert sha(output)==expected and sha(src)==raw
    paths,other,names=origins[src]
    assert paths==[]
    assert observed(output)==([(29,list(text.encode()))],other,names)
    record=dict(source=src.name,input_sha256=raw,request=text,policy=label,output_sha256=expected,
                retained=other,symbols=len(names),names_sha256=hashlib.sha256(json.dumps(names).encode()).hexdigest())
    if src==tight:
        unused=a['out']/f'pool-only-{i}.elf'
        record['pure_pool_refusal']=run(a['symbol_package']/'SymbolRunpathMain.lean','set',src,unused,text,ok=False)
        assert not unused.exists()
        record['ordered_names']=names
    results.append(record)
roundtrip=a['out']/'roundtrip.elf'
run(a['bundle']/'sources/TypedRunInsertion.lean',tight,roundtrip,'roundtrip','xxxxxxxx')
assert sha(roundtrip)=='06bbb70c58e1436d78e19ddab5a80535c452d9de36216df8fe24b4134b37d171'
assert observed(roundtrip)==origins[tight]
# Fresh in-pool writes can alter a symbol at a nonzero index denoting empty text.
bad=a['out']/'live-empty.elf'
b=apt.read_bytes()
assert int.from_bytes(b[768:772],'little')==56
bad.write_bytes(b[:768]+(1691).to_bytes(4,'little')+b[772:])
assert observed(bad)[2][3]==(True,[])
sentinel=a['out']/'sentinel'; sentinel.write_bytes(b'KEEP')
error=run(here/'sources/RehomeChoiceMain.lean',bad,sentinel,'$ORIGIN/lib',ok=False)
assert sentinel.read_bytes()==b'KEEP'
print(json.dumps(dict(cases=results,roundtrip_sha256=sha(roundtrip),roundtrip_reader_restored=True,
                      live_empty_source=sha(bad),refusal=error,sentinel_unchanged=True),indent=2))
