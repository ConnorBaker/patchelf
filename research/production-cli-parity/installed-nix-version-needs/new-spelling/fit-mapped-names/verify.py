"""Compile and kernel-check the research leaves against the prebuilt 9e artifact cone."""
import argparse
from functools import cache
import gzip
import hashlib
import json
import os
import shutil
from pathlib import Path
import subprocess

packet = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for key in ['sdk', 'product', 'out']:
    parser.add_argument('--'+key, type=Path, required=True)
parser.add_argument('--reuse',type=Path,help="Reuse strictly matching previously checked research leaves")
parser.add_argument('--elected',action='store_true',help='Include the mapped DYNAMIC/version-demand successor')
parser.add_argument('--election-cache',type=Path,help='Source/ and lib siblings from the pinned 9e election proof stage')
args = parser.parse_args()
product, sdk, out = (p.resolve() for p in (args.product, args.sdk, args.out))
out.mkdir(exist_ok=False, parents=True)
build = out/'build'
build.mkdir()
lib = product/'.lake/build/lib/lean'
external = product/'.lake/packages/Cli/.lake/build/lib/lean'
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (build, lib, external))),
           PATH=str(sdk/'bin')+os.pathsep+os.environ['PATH'])

def command(args):
    return subprocess.check_output(args, cwd=build, env=env)

def blob(repo, rev, path):
    return command(['git','-C',repo,'show',rev+':'+str(path)])

@cache
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def lines(path):
    ls = path.read_bytes().splitlines()
    return [len(ls),sum(bool(x.strip()) for x in ls)]

def mod(name, suffix):
    return Path(*name.split('.')).with_suffix(suffix)

repo = command(['git','-C',packet,'rev-parse','--show-toplevel']).decode().strip()
authority = command(['git','-C',product,'rev-parse','HEAD']).decode().strip()
assert authority == '9e5495de182db9f7df58538016358a496d88cf9d'
version = command(['lean','--version']).decode().strip()
assert 'version 4.29.1' in version
catalog = json.loads((packet/'sources.json').read_text())
election = {}
if args.elected:
    election = json.loads((packet/'elected/sources.json').read_text())
    catalog.update(election)
    catalog.update({'SlotElection':None,'InspectElection':None})
    # Bind the complete namespace before installing the two research Patchelf.Elf leaves.
    for f in (lib/'Patchelf').rglob('*'):
        if f.is_file() and not any(str(f.relative_to(lib)).startswith(str(mod(n,''))+'.') for n in election):
            dst=build/f.relative_to(lib)
            dst.parent.mkdir(parents=True,exist_ok=True)
            dst.symlink_to(f)
fresh, prod, cones, extern = {}, {}, {}, {}
def bind(name):
    if name in prod:
        return
    src = product/mod(name,'.lean')
    obj = lib/mod(name,'.olean')
    setup = product/'.lake/build/ir'/mod(name,'.setup.json')
    assert src.read_bytes() == blob(product,'HEAD',Path('lean')/src.relative_to(product))
    deps = json.loads(setup.read_bytes())['importArts']
    edges = {}
    prod[name] = dict(source=sha(src),olean=sha(obj),setup=sha(setup),lines=lines(src),facets=edges)
    for dep, paths in deps.items():
        if dep.startswith('Cli.'):
            f = product/'.lake/packages/Cli'/mod(dep,'.lean')
            extern[dep] = dict(source=sha(f),lines=lines(f),olean=sha(Path(paths[0])))
        if not dep.startswith('Patchelf.'):
            continue
        facets = {}
        for raw in paths:
            f = Path(raw)
            ext = ''.join(f.suffixes)
            same = lib/mod(dep,ext)
            assert sha(f) == sha(same), (name,dep,ext)
            facets[ext] = sha(same)
        edges[dep] = facets
        bind(dep)

previous = {}
if args.reuse:
    prior=json.loads(gzip.decompress((args.reuse/'bindings.json.gz').read_bytes()))
    assert prior['authority']==authority and prior['sdk']==version
    previous=prior['research']

for name, fund in catalog.items():
    src = build/mod(name,'.lean')
    src.parent.mkdir(parents=True,exist_ok=True)
    local = packet/('elected' if name in ('SlotElection','InspectElection') else '')/src.name
    src.write_bytes(blob(repo,*fund) if fund else local.read_bytes())
    cone = set()
    direct = {}
    for raw in command(['lean','--deps',str(src.relative_to(build))]).decode().splitlines():
        f = Path(raw).resolve()
        if f.is_relative_to(build):
            n = '.'.join(f.relative_to(build).with_suffix('').parts)
            cone.update({n,*cones[n]})
        elif f.is_relative_to(lib):
            n = '.'.join(f.relative_to(lib).with_suffix('').parts)
            bind(n)
            cone.update({n,*prod[n]['facets']})
        else:
            assert f.is_relative_to(sdk/'lib/lean') or f.is_relative_to(external),f
            continue
        direct[n]=sha(f)
    cones[name] = sorted(cone)
    obj = build/mod(name,'.olean')
    if (name in previous and previous[name]['source'] == sha(src)
            and previous[name]['imports'] == direct):
        saved = previous[name]
        prior_file = args.reuse/'build'/obj.relative_to(build)
        assert sha(prior_file) == saved['olean']
        for ext in ['.olean','.ir','.olean.private','.olean.server']:
            old = prior_file.with_suffix(ext)
            if old.is_file():
                shutil.copyfile(old,src.with_suffix(ext))
        fresh[name] = {**saved,'reused':True}
        continue
    if args.election_cache and name in election:
        donor = args.election_cache.resolve()
        assert sha(donor/src.relative_to(build)) == sha(src)
        assert all(sha(donor/'lib'/mod(n,'.olean')) == h for n,h in direct.items())
        for ext in ['.olean','.ir','.olean.private','.olean.server']:
            old = donor/'lib'/mod(name,ext)
            if old.is_file(): shutil.copyfile(old,src.with_suffix(ext))
        assert sha(obj) == sha(donor/'lib'/mod(name,'.olean'))
        compiler = b'Original 9e election artifact, source and imported modules rebound by digest.'
    else:
        compiler = command(['lean','-j1','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',
                            str(obj.relative_to(build)),str(src.relative_to(build))])
    kernel = subprocess.run(['leanchecker','--verbose',name],env=env,cwd=build,check=True,capture_output=True)
    fresh[name] = dict(source=sha(src),olean=sha(obj),lines=lines(src),imports=direct,
                       compiler=compiler.decode(),kernel=(kernel.stdout+kernel.stderr).decode())
    print(name,flush=True)
cost = {}
for n in ['SlotVersion','TypedSlot','TypedVersions','SlotEmit','SlotMapped'] + (['SlotElection','InspectElection'] if args.elected else []):
    cost[n] = {}
    for k,registry in [('research',fresh),('product',prod)]:
        sizes = [registry[m]['lines'] for m in [n,*cones[n]] if m in registry]
        cost[n][k] = [len(sizes),sum(a for a,b in sizes),sum(b for a,b in sizes)]
report = dict(authority=authority,sdk=version,research=fresh,product=prod,external=extern,cost=cost)
(out/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(report,sort_keys=True).encode(),mtime=0))
(out/'cost.json').write_text(json.dumps(cost,indent=2)+'\n')
