#!/usr/bin/env python3
"""Compile the joined proof on a prebuilt pinned product, then exercise the original source qualifier."""
import argparse
import hashlib
from functools import cache
import json
import os
from pathlib import Path
import shutil
import subprocess

ap = argparse.ArgumentParser()
for arg in ('sdk','product','out','cli','lib'):
    ap.add_argument('--'+arg, type=Path, required=True)
ap.add_argument("--reuse",type=Path,help="Verified previous replay; reuse only transitively identical proof modules")
ap.add_argument('--normal-step',action='store_true',help='Verify the normal flag-state successor and relocation controls')
args=ap.parse_args()
here=Path(__file__).resolve().parent
repo=Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
product=args.product.resolve()
sdk=args.sdk.resolve()
out=args.out.resolve()
out.mkdir(exist_ok=False)
build=out/'build'
build.mkdir()
lib=product/'.lake/build/lib/lean'
external=product/'.lake/packages/Cli/.lake/build/lib/lean'
env=dict(os.environ,PATH=f"{sdk/'bin'}:{os.environ['PATH']}",LEAN_PATH=os.pathsep.join(map(str,(build,lib,external))))
def run(argv,check=True):
    r=subprocess.run(argv,cwd=build,env=env,text=True,capture_output=True)
    if check and r.returncode:
        raise RuntimeError((argv,r.returncode,r.stdout,r.stderr))
    return r
@cache
def sha(path):
    return hashlib.file_digest(path.open('rb'),'sha256').hexdigest()
def counts(path):
    lines=path.read_bytes().splitlines()
    return [len(lines),sum(bool(line.strip()) for line in lines)]
def modpath(name):
    return Path(*name.split('.'))
def fs(name):
    return build/(str(modpath(name))+'.lean')
def mod(file):
    return '.'.join(file.with_suffix('').parts)
def stored_source(dst,src):
    dst.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src,dst)
for dest,source in json.loads((here/'existing-sources.json').read_text()).items():
    stored_source(build/dest,repo/source)
for src in (here/'proof').rglob('*.lean'):
    stored_source(build/src.relative_to(here/'proof'),src)
# Lean selects a namespace directory as a unit. Bind every inherited
# compiler facet to this one frozen product before installing research leaves.
for facet in (lib/'Patchelf').rglob('*'):
    rel=facet.relative_to(lib)
    dst=build/rel
    if facet.is_file() and not dst.exists():
        dst.parent.mkdir(parents=True,exist_ok=True)
        dst.symlink_to(facet)
order='Patchelf.Elf.ClassViewFrame Patchelf.Elf.ClassDynamicReadback ProgramBacking AllocationBacking NoteMemoryView ReadWindow Fields HeaderProjection TableProjection MovedPool MovedHeaders SelectedPlacement MovedParse FreshPool FreshTyped MappedWire PlacedMapped PlacedQualify FreshFile Use'.split()
if args.normal_step:
    step=here/'normal-step'
    for dest,source in json.loads((step/'existing-sources.json').read_text()).items():
        stored_source(build/dest,repo/source)
    for src in step.glob('*.lean'):
        stored_source(build/src.name,src)
    run(['patch','--batch','--forward','-p0','-i',str(step/'source.patch')])
    order[order.index('FreshFile'):order.index('FreshFile')]=['Relocations','StopStep','FlagPathStep','MovedRelocations']
authority=run(['git','-C',str(product),'rev-parse','HEAD']).stdout.strip()
assert authority in ['8d12764b3c2f11716b91f5e4a33b1c18f4c1d934','5ca0542cf06615a42166a5d6e8d94be7c1f3f940']
import gzip
previous=json.loads(gzip.decompress((args.reuse/'bindings.json.gz').read_bytes())) if args.reuse else None
if previous:
    assert previous['authority']==authority
research={}
parents={}
ancestors={}
sdkroot=sdk/'lib/lean'
def prod(name):
    if name in parents:
        return
    src=product/(str(modpath(name))+'.lean')
    setup=product/'.lake/build/ir'/(str(modpath(name))+'.setup.json')
    if not src.exists() or not setup.exists():
        raise RuntimeError(('unbound project module',name))
    assert subprocess.check_output(['git','-C',product,'show',f'HEAD:lean/{src.relative_to(product)}']) == src.read_bytes()
    obj=lib/(str(modpath(name))+'.olean')
    attrs=json.loads(setup.read_text())['importArts']
    parents[name]={'source':sha(src),'olean':sha(obj),'lines':counts(src),'bindings':{}}
    for dep,facets in attrs.items():
        if not dep.startswith('Patchelf.'):
            continue
        for path in map(Path,facets):
            suffixes=''.join(path.suffixes)
            current=lib/(str(modpath(dep))+suffixes)
            assert sha(path)==sha(current),(name,dep,path)
        parents[name]['bindings'][dep]=sha(lib/(str(modpath(dep))+'.olean'))
        prod(dep)
for name in order:
    src=fs(name)
    deps=run(['lean','--deps',str(src.relative_to(build))]).stdout.splitlines()
    cone=set()
    for item in map(Path,deps):
        item=item.resolve()
        if item.is_relative_to(build):
            child=mod(item.relative_to(build))
            cone.update([child,*ancestors[child]])
        elif item.is_relative_to(lib):
            child=mod(item.relative_to(lib))
            prod(child)
            cone.update([child,*parents[child]['bindings']])
        elif not(item.is_relative_to(sdkroot) or item.is_relative_to(external)):
            raise RuntimeError(('unexpected dependency',item))
    ancestors[name]=sorted(cone)
    obj=src.with_suffix('.olean')
    hit={child:sha(fs(child).with_suffix('.olean')) if child in research else parents[child]['olean'] for child in cone}
    prior=previous and previous['fresh'].get(name)
    if prior and prior['source']==sha(src) and prior['imports']==hit and all(
            not research.get(child,{}).get('freshlyChanged',False) for child in cone):
        old=args.reuse/'build'/modpath(name)
        for suffix in ['.olean','.olean.private','.olean.server','.ir']:
            f=old.with_suffix(suffix)
            if f.is_file(): shutil.copyfile(f,src.with_suffix(suffix))
        assert sha(obj)==prior['olean']
        research[name]={**prior,'freshlyChanged':False,'reuse':True}
        continue
    log=run(['lean','-j1','-DmaxHeartbeats=200000','-DwarningAsError=true','-o',str(obj),str(src.relative_to(build))])
    audit=run(['leanchecker','--verbose',name])
    research[name]={'freshlyChanged':True,'reuse':False,'source':sha(src),'olean':sha(obj),'lines':counts(src),'imports':hit,'compiler':log.stdout,'kernel':audit.stdout+audit.stderr}
results=[]
for key,original,expected in [('cli',args.cli,'099b6b11e5063e0dedf60106a73ce6267634182cbf6b41d888d660c07f4adb1d'),('lib',args.lib,'e27c051675a415c142ea2fe83153350691d41c45a8dd17a8663da5b44341e690')]:
    f=original.resolve()
    assert sha(f)==expected
    for kind in ['request','growing','existing','oldpart']:
        request=here/'requests'/f'{key}.{kind}'
        proc=run(['lean','--run','Use.lean',str(f),str(request)],False)
        if kind=='existing':
            assert proc.returncode and 'existing spelling' in proc.stderr
        else:
            assert proc.returncode==0,(key,kind,proc.stderr)
        results.append([key,kind,expected,sha(request),proc.returncode,proc.stdout,proc.stderr])
    if args.normal_step:
        for module,kinds in [('RunRelocations',['request','growing','existing','oldpart']),('RelocDamage',['growing'])]:
            requests=[here/'requests'/f'{key}.{kind}' for kind in kinds]
            proc=run(['lean','--run',module+'.lean',str(f),*map(str,requests)])
            assert len(proc.stdout.splitlines())==len(requests)
            results.append([key,module,expected,[sha(r) for r in requests],proc.returncode,proc.stdout,proc.stderr])
    assert sha(f)==expected
summary={}
for root in ['FreshFile','Use']:
    names=[root]+ancestors[root]
    summary[root]={}
    for label,group in [('research',research),('product',parents)]:
        subset=[group[n]['lines'] for n in names if n in group]
        summary[root][label]=[len(subset),*map(sum,zip(*subset))]
ext={}
for name in ancestors['Use']:
    if name not in parents: continue
    meta=json.loads((product/'.lake/build/ir'/(str(modpath(name))+'.setup.json')).read_text())
    for m,art in meta['importArts'].items():
        if m not in ('Cli.Basic','Cli.Extensions'): continue
        efile=product/'.lake/packages/Cli'/(str(modpath(m))+'.lean')
        ext[m]={'source':sha(efile),'lines':counts(efile),'olean':sha(Path(art[0]))}
report={'externalCli':ext,'authority':authority,'sdk':run(['lean','--version']).stdout.strip(),'productBindings':parents,'fresh':research,'cost':summary,'sourceCases':results}
import gzip
(out/'summary.json').write_text(json.dumps({'authority':authority,'cost':summary,'sourceCases':results},indent=2)+'\n')
(out/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(report,sort_keys=True,separators=(',',':')).encode(),mtime=0))
print(json.dumps(summary))
