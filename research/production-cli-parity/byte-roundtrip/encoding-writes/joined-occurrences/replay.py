"""Bind the combined default product and its public Main equation to its immediate predecessor."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
for n in ['repo','sdk-bin']:p.add_argument('--'+n,required=True,type=Path)
for n in ['before','joined','cli-repo']:p.add_argument('--'+n,type=Path)
p.add_argument('--sources-only',action='store_true',help='Verify all Git inputs without compiling them')
p.add_argument('--controls',action='store_true',help='Regenerate eight ELF fixtures and run all 320 actual flag calls.')
a=p.parse_args();repo,sdk=a.repo.resolve(),a.sdk_bin.resolve()
if bool(a.before)!=bool(a.joined) or bool(a.cli_repo)==bool(a.before):p.error('supply --before and --joined, or --cli-repo')
leaf='research/production-cli-parity/runtime-path-stop/path-occurrence-alias/shared-request/joined-ad5f'
def git(spec):return subprocess.check_output(['git','-C',repo,'show',spec])
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def check(tier,ledger,exact=True):
    d=json.load(gzip.open(ledger));env=dict(os.environ,LEAN_PATH=str(tier))
    for m,rec in d.items():
        f=Path(*m.split('.'))
        for ext,h in {'.lean':rec['source'],'.olean':rec['artifact'],**rec['facets']}.items():
            if exact or ext=='.lean':assert sha(tier/f.with_suffix(ext))==h,(m,ext)
        deps=subprocess.check_output([sdk/'lean','--deps',f.with_suffix('.lean')],cwd=tier,env=env,text=True)
        edges={'.'.join(x.relative_to(tier).with_suffix('').parts):sha(x) for x in map(Path,deps.splitlines()) if x.is_relative_to(tier)}
        assert set(edges)==set(rec['direct']),m
        if exact:assert edges==rec['direct'],m
    return len(d)
def materialize(tier,rev,ledger,parent=None):
    records=json.load(gzip.open(ledger));tier.mkdir()
    (tier.parent/'version').write_bytes(git(rev+':version'))
    deps=json.loads(git(rev+':lean/lake-manifest.json'))['packages'][0]['rev']
    done=set();changed=set()
    for m,rec in records.items():
        f=Path(*m.split('.')).with_suffix('.lean')
        b=(subprocess.check_output(['git','-C',a.cli_repo,'show',deps+':'+str(f)])
            if m.startswith('Cli.') else git(rev+':lean/'+str(f)))
        assert hashlib.sha256(b).hexdigest()==rec['source'],m
        (tier/f.parent).mkdir(parents=True,exist_ok=True);(tier/f).write_bytes(b)
        if parent is None or (parent/f).read_bytes()!=b:changed.add(m)
    if a.sources_only:return
    env=dict(os.environ,LEAN_PATH=str(tier),PATH=str(sdk)+':'+os.environ['PATH'])
    def build(m):
        f=Path(*m.split('.'))
        if m in changed:
            subprocess.run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',f.with_suffix('.olean'),f.with_suffix('.lean')],cwd=tier,env=env,check=True)
        else:
            for ext in ['.olean',*records[m]['facets']]:
                os.link(parent/f.with_suffix(ext),tier/f.with_suffix(ext))
    with ThreadPoolExecutor(4) as pool:
        while len(done)<len(records):
            ready=[m for m,v in records.items() if m not in done and v['direct'].keys()<=done]
            assert ready
            changed.update(m for m in ready if changed.intersection(records[m]['direct']))
            list(pool.map(build,ready));done.update(ready)
    print('compiled',len(changed),'modules from',rev,flush=True)

with tempfile.TemporaryDirectory(prefix='patchelf-joined-occurrences-') as tmp:
    d=Path(tmp)
    if a.cli_repo:
        before,joined=d/'previous',d/'current'
        materialize(before,'ebde669f86731d8f5665eefb6d25d63040383893',here.parent/'bindings.json.gz')
        materialize(joined,'357a6fc95b31b7819382a364663a8fa4ebc81108',here/'bindings.json.gz',before)
        if a.sources_only:
            print('Both 155-module Git source rosters match.');sys.exit(0)
    else:
        before,joined=a.before.resolve(),a.joined.resolve()
    print('bound',check(before,here.parent/'bindings.json.gz',not a.cli_repo),check(joined,here/'bindings.json.gz',not a.cli_repo),flush=True)
    env=dict(os.environ,LEAN_PATH=str(d)+':'+str(joined),OCCURRENCE_ANCESTOR=str(before),PATH=str(sdk)+':'+os.environ['PATH'])
    def run(args,**kw):return subprocess.run(args,cwd=d,env=env,check=True,**kw)
    def peer(name):return git('34c25ea7f3baaf68ca5a3ac69ddc7508cf786031:'+leaf+'/'+name)
    for name in ['Law','WriterLaw','Fused','KernelInventory','Grid']:
        (d/(name+'.lean')).write_bytes(peer(name+'.lean'))
    for name in ['Law','WriterLaw','Fused']:
        run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',name+'.olean',name+'.lean'])
    run([sdk/'leanchecker','Fused','Patchelf','Patchelf.Main'])
    meta=run([sdk/'lean','-DwarningAsError=true','KernelInventory.lean'],capture_output=True).stdout
    assert meta==(here/'metadata.log').read_bytes()
    assert meta.split(b': ',1)[1]==peer('metadata.log').split(b': ',1)[1]
    if a.controls:
        import runpy
        sh='research/production-cli-parity/runtime-path-stop/path-occurrence-alias'
        (d/'generate.py').write_bytes(git('3ba97ff8:'+sh+'/replay.py').split(b'report = {}')[0])
        run([sys.executable,'generate.py','/bin/true','/bin/true',d/'fixtures'])
        (d/'historical.py').write_bytes(git('8204d06a8:'+sh+'/shared-request/check.py'))
        gen=runpy.run_path(str(d/'historical.py'))
        gen['numbered_sources'](d/'fixtures',d/'pairs')
        for name,tier in [('b-out',before),('c-out',joined)]:
            out=d/name;out.mkdir()
            for provider in ['one','two','new']:(out/provider).symlink_to(d/'fixtures'/provider)
            with (d/(name+'.log')).open('w') as log:
                subprocess.run([sdk/'lean','--run','Grid.lean',d,out],cwd=d,env=dict(env,LEAN_PATH=str(tier)),check=True,stdout=log)
        (d/'compare.py').write_bytes(peer('compare.py'));run([sys.executable,'compare.py',d],stdout=subprocess.DEVNULL)
    print('Joined source and matching parent Main bound; strict proof, metadata and kernels pass.')
