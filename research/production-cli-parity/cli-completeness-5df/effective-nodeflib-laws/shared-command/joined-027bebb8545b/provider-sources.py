"""rebind.py RESEARCH_TREE SDK_BIN MAIN_TIER MAIN_LEDGER NEW_DIR"""
import concurrent.futures, gzip, hashlib, io, json, os, shutil, subprocess, sys, tarfile
from graphlib import TopologicalSorter
from pathlib import Path
repo,sdk,donor,lower,d=map(lambda x:Path(x).resolve(),sys.argv[1:])
here=repo/'research/production-cli-parity/cli-completeness-5df/effective-nodeflib-laws/shared-command/joined-ceeccc32'
base=repo/'research/production-cli-parity/provider-name-retention'
upper=base/'source-public/integrated-42bf'
previous=upper.parent/'integrated-b192'
old=upper.parent/'partial-joined'
def load(f):return json.load(gzip.open(f))
def git(c,p):return subprocess.check_output(['git','-C',repo,'show',c+':'+str(p)])
def sha(b):return hashlib.sha256(b).hexdigest()
def readsha(f):return sha(f.read_bytes())
table=load(upper/'bindings.json.gz')
routes=load(old/'routes.json.gz')
main=load(lower)

w=d/'work';w.mkdir(exist_ok=True,parents=True)
env={**os.environ,'LEAN_PATH':str(w),'PATH':str(sdk)+':'+os.environ['PATH']}
archive=tarfile.open(fileobj=io.BytesIO(git(*routes['archive'])))
def rel(m):return Path(*m.split('.')).with_suffix('.lean')
def parent(m,route):
    kind,*v=route
    if kind=='git':return git(*v)
    if kind=='archive':return archive.extractfile(v[0]).read()
    if kind=='file':return (old/'source'/v[0]).read_bytes()
    if kind=='patch':
        import tempfile
        with tempfile.TemporaryDirectory() as t:
            f=Path(t)/rel(m);f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(parent(m,v[0]))
            subprocess.run(['patch','--silent','-p1','-i',old/'source'/v[1]],cwd=t,check=True)
            return f.read_bytes()
    if kind=='product':return git(routes['product'],'lean/'+str(rel(m)))
    raise ValueError(route)
terminal='research/lean-api-audits/mixed-plan-feasibility/provider-commutation/terminal-cache/'
for m in table.keys()-main.keys():
    f=rel(m)
    if (upper/'src'/f.name).is_file():s=(upper/'src'/f.name).read_bytes()
    elif m in ('Guard','Closure'):s=git('2ccaab9d305533e26d12cb2ffde61ffe86c76937',terminal+m+'.lean')
    elif m=='Shared':s=git('ad12c5fbc0888486e0b7e2ce8d33e232c251872d',terminal+'wp/Shared.lean')
    else:s=parent(m,routes['routes'][m])
    assert sha(s)==table[m]['source'],m
    dest=w/f;dest.parent.mkdir(exist_ok=True,parents=True)
    dest.write_bytes(s)
subprocess.run(['patch','--silent','-p1','-i',previous/'BareCommand.patch'],cwd=w,check=True)
subprocess.run(['patch','--silent','-p1','-i',here/'provider/source.patch'],cwd=w,check=True)
expected=load(repo/'research/production-cli-parity/cli-completeness-5df/effective-nodeflib-laws/shared-command/joined-912e9c71f/provider/bindings.json.gz')
for m,row in expected.items():
 if not m.startswith(('Patchelf.','Cli.')):assert readsha(w/rel(m))==row['source'],m
print('Verified provider research sources')
