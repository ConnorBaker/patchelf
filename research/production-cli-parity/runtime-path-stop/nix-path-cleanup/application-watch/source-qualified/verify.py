"""Compile and kernel-check the registered source-qualified application watch callers."""
import argparse
import gzip
import fcntl
import hashlib
import json
import os
import re
import subprocess
import tarfile
from pathlib import Path

home = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for key in ('lean', 'project', 'work'):
    parser.add_argument('--'+key,type=Path,required=True)
parser.add_argument('--parent-dir',type=Path,default=home.parent)
parser.add_argument('--root',action='append',help='verify a subset of the registered roots')
parser.add_argument('--resume',action='store_true',help='reuse exact prior compiler/input receipts in the same work directory')
args=parser.parse_args()
lean,project,work,parent=(f.resolve() for f in (args.lean,args.project,args.work,args.parent_dir))
manifest=json.loads((home/'manifest.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
hashed=lambda f:sha(f.read_bytes())
def git(*argv,cwd=project):
    return subprocess.check_output(['git',*argv],cwd=cwd)
assert git('rev-parse','HEAD').decode().strip()==manifest['production']
assert not git('diff','HEAD','--','.')
old=json.loads((parent/'prerequisites.json').read_text())
archive=parent.parent.parent/'public-symbol-choice/fixed-source-meaning/sources.tar.gz'
assert hashed(archive)==manifest['archive']
work.mkdir(exist_ok=args.resume)
lock=(work/'.verify-lock').open('a')
fcntl.flock(lock,fcntl.LOCK_EX | fcntl.LOCK_NB)
src,obj,discovery,logs=(work/x for x in ('src','lib','discovery','logs'))
for directory in (src,obj,discovery,logs):directory.mkdir(exist_ok=True)
prod=project/'.lake/build/lib/lean';cli=project/'.lake/packages/Cli/.lake/build/lib/lean'
sdk=lean.parent.parent/'lib/lean'
sdk_sha=hashed(lean)
nodes={}; all_sources={}; phases={}
expected_file=home/'records/catalogue.json.gz'
expected=json.loads(gzip.decompress(expected_file.read_bytes())) if expected_file.exists() else {}
def facets(base,m):
    return {s:hashed(base/(m+s)) for s in ('.olean','.olean.private','.olean.server','.ir') if (base/(m+s)).is_file()}
def link(base,module,origin):
    target=base/module; target.parent.mkdir(exist_ok=True,parents=True)
    if not target.exists():target.symlink_to(origin)
for pool in (prod,):
    for f in (pool/'Patchelf').rglob('*'):
        if f.is_file():
            rel=f.relative_to(pool)
            link(obj,rel,f);link(discovery,rel,f)
with tarfile.open(archive) as tar:
    for m,row in manifest['research'].items():
        name=m+'.lean'; kind=row['sourceKind']
        if kind=='local':body=(home/'src'/name).read_bytes()
        elif kind=='parent-file':body=(parent/'src'/name).read_bytes()
        elif kind=='prior-archive':body=tar.extractfile(name).read()
        elif kind=='parent-blob':
            body=(gzip.decompress((parent/'records/SonameProjection.lean.gz').read_bytes())
                  if m=='SonameProjection' else git('cat-file','blob',old[m],cwd=parent))
            assert hashlib.sha1(b'blob '+str(len(body)).encode()+b'\0'+body).hexdigest()==old[m]
        else:raise ValueError(kind)
        assert sha(body)==row['source'],m
        f=src/name;f.parent.mkdir(parents=True,exist_ok=True)
        if not f.exists() or f.read_bytes()!=body:f.write_bytes(body)
        all_sources[m]=f
        fake=discovery/(m+'.olean');fake.parent.mkdir(parents=True,exist_ok=True)
        assert not fake.is_symlink(),m
        fake.touch()
def call(argv,first):
    env=dict(os.environ,PATH=str(lean.parent)+os.pathsep+os.environ['PATH'],
             LEAN_PATH=os.pathsep.join(map(str,[first,prod,cli])))
    result=subprocess.run(argv,cwd=src,env=env,text=True,capture_output=True)
    if result.returncode:
        print(result.stdout+result.stderr,flush=True);result.check_returncode()
    return result.stdout+result.stderr
def deps(f,first):
    entries=[];sdeps=[]
    for line in call([lean,'--deps',f],first).splitlines():
        file=Path(line)
        for base in (first,prod,cli):
            if file.is_relative_to(base):
                entries.append(str(file.relative_to(base).with_suffix('')));break
        else:
            assert file.is_relative_to(sdk),file
            sdeps.append(str(file.relative_to(sdk)))
    return entries,sdeps
def visit(m):
    if m in nodes:return
    r=m in all_sources
    f=all_sources.get(m,project/(m+'.lean'));base=obj if r else prod
    if not f.exists():f=project/'.lake/packages/Cli'/(m+'.lean');base=cli
    direct,sd=deps(f,discovery)
    for dep in direct:visit(dep)
    inputs={k:phases[k] for k in direct}
    stamp=dict(compiler=sdk_sha,source=hashed(f),inputs=inputs,sdkImports=sd)
    tag=m.replace('/','_');record=logs/(tag+'.json')
    if r:
        previous=json.loads(record.read_text()) if args.resume and record.exists() else {}
        if not(previous.get('input')==stamp and previous.get('output')==facets(obj,m) and '.olean' in previous['output']):
            out=obj/(m+'.olean');out.parent.mkdir(parents=True,exist_ok=True)
            assert not out.is_symlink()
            cmd=[lean,'-j1','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',out,f.relative_to(src)]
            log=call(cmd,obj);(logs/(tag+'.log')).write_text(log)
            assert 'sorryAx' not in log,m
            record.write_text(json.dumps(dict(input=stamp,output=facets(obj,m)),sort_keys=True)+'\n')
            print('compiled',m,flush=True)
    assert deps(f,obj)==(direct,sd),m
    fac=facets(base,m)
    assert '.olean' in fac,m
    nodes[m]=dict(owner='research' if r else ('external' if base==cli else 'production'),source=stamp['source'],
                  imports=direct,sdkImports=sd,facets=fac,physical=len(f.read_bytes().splitlines()),
                  nonblank=sum(bool(x.strip()) for x in f.read_bytes().splitlines()))
    phases[m]=sha(json.dumps(dict(input=stamp,output=fac),sort_keys=True).encode())
    if m in expected.get('nodes',{}):assert nodes[m]==expected['nodes'][m],m
roots=args.root or ['JointUseful','JointChoice','JointMain','JointProbe','WatchMain','BranchRead','CleanPlan','JointCompatibility']
def closure(m):
    seen=set()
    def go(k):
        if k not in seen:
            seen.add(k)
            for dep in nodes[k]['imports']:go(dep)
    go(m);return seen
for m in roots:visit(m)
def cost(ks):
    return dict(modules=len(ks),physical=sum(nodes[k]['physical'] for k in ks),
                nonblank=sum(nodes[k]['nonblank'] for k in ks),direct=sum(len(nodes[k]['imports']) for k in ks),
                transitive=sum(len(closure(k))-1 for k in ks),
                research=sum(nodes[k]['owner']=='research' for k in ks),
                owners={owner:{'modules':sum(nodes[k]['owner']==owner for k in ks),
                               'physical':sum(nodes[k]['physical'] for k in ks if nodes[k]['owner']==owner)}
                        for owner in ('research','production','external')})
for m in roots:
    log=call([lean.with_name('leanchecker'),'--verbose',m],obj)
    (logs/(m+'.kernel')).write_text(log)
costs={m:cost(closure(m)) for m in roots}
old_graph=json.loads(gzip.decompress((parent/'records/catalogue.json.gz').read_bytes()))['nodes']
old_command=closure('WatchMain') if 'WatchMain' in nodes else set()
for m,row in nodes.items():
    old_row=old_graph.get(m)
    if old_row and (row['owner'] != 'research' or m in old_command):
        assert row['source']==old_row['source'] and [n for n in row['imports'] if nodes[n]['owner']!='external']==old_row['imports'],m
        if row['owner'] != 'research':
            assert row['facets']['.olean']==old_row['artifact'],m
subset={name:cost(set().union(*(closure(k) for k in selected if k in nodes))) for name,selected in
        {'theoremAndCommand':['JointUseful','JointMain'],'plusSourceProbe':['JointUseful','JointMain','JointProbe'],
         'includingPrevious':['JointUseful','JointMain','JointProbe','WatchMain']}.items()}
if 'JointChoice' in nodes:
    attrs=['Patchelf.Research.JointWatch.set_useful','Patchelf.Research.JointWatch.set_sound','Patchelf.Research.JointWatch.result','Patchelf.Research.StoredObservation.projection_ready']
    audit_imports=['JointChoice']
    if 'JointUseful' in nodes:
        audit_imports.append('JointUseful')
        attrs.extend(['Patchelf.Research.JointWatch.set_from_resources','Patchelf.Research.JointWatch.qualify_resources'])
    if 'CleanPlan' in nodes:
        audit_imports.append('CleanPlan')
        attrs.append('Patchelf.Elf.ClassView.MappedPathSet.realize_plan')
    if 'JointCompatibility' in nodes:
        audit_imports.append('JointCompatibility')
        attrs.extend('Patchelf.Research.JointWatch.'+n for n in ['previous_success','set_unqualified','choose_unqualified'])
    audit=src/'CheckQualifiedAxioms.lean' 
    audit.write_text(''.join('import '+m+'\n' for m in audit_imports) + ''.join('#print axioms '+name+'\n' for name in attrs))
    log=call([lean,'-DwarningAsError=true',audit],obj)
    assert len(log.splitlines()) >= len(attrs) and all(name in log for name in attrs)
    assert all(x in {'propext','Classical.choice','Quot.sound'} for names in re.findall(r'axioms: \[([^\]]*)\]',log) for x in names.split(', '))
    assert 'sorry' not in log.lower()
    (logs/'root-axioms.txt').write_text(log)
sdk_inputs={name:hashed(sdk/name) for name in sorted({path for node in nodes.values() for path in node['sdkImports']})}
result=dict(sdkInputs=sdk_inputs,compiler=sdk_sha,parent=manifest['production'],roots=costs,groups=subset,checker=hashed(lean.with_name('leanchecker')),parentReceipt=hashed(parent/'records/parent-build.json'),union=cost(set(nodes)),nodes=nodes)
if expected:
    for k,v in sdk_inputs.items():assert v==expected['sdkInputs'][k],k
    assert expected['compiler']==sdk_sha and expected['checker']==result['checker']
    if not args.root:assert result==expected,'registered source graph differs from frozen roots'
(work/'catalogue.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
print(json.dumps(costs,sort_keys=True))
