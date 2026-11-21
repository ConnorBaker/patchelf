"""Rebuild changed normal sources and research callers from the archived, verified 912 prefix."""
from pathlib import Path
import argparse, gzip, hashlib, io, json, os, shutil, subprocess, tarfile, tempfile
p=Path(__file__).resolve().parent
parser=argparse.ArgumentParser();parser.add_argument('--repo',required=True,type=Path);parser.add_argument('--lower',required=True,type=Path);parser.add_argument('--sdk',required=True,type=Path)
parser.add_argument('--bound',type=Path,help='Use matching candidate interfaces after verifying recreated sources and every facet digest')
args=parser.parse_args();g=args.repo.resolve()
git=lambda *cmd: subprocess.check_output(['git',*cmd],cwd=g)
original='1601a8dcc'; product='21a66caa3'
roster=next(k for k in git('ls-tree','-r','--name-only',original).decode().splitlines() if k.endswith('shared-dispatch/on-912/joint.gz'))
def old(file): return git('show',original+':'+str(Path(roster).parent/file))
baseline=json.loads(gzip.decompress(old('main.gz'))); source_map=json.loads(old('sources.json'))
new=json.loads(gzip.decompress((p/'bindings.json.gz').read_bytes()))
digest=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix='dependency-edit-library-') as temp:
    root=Path(temp);w=root/'lean';w.mkdir();(root/'version').write_bytes(git('show',product+':version'))
    env=dict(os.environ,PATH=str(args.sdk.resolve())+':'+os.environ['PATH'],LEAN_PATH=str(w))
    run=lambda cmd,where=w: subprocess.check_output(cmd,cwd=where,env=env)
    for n,r in baseline.items():
        k=Path(n.replace('.','/'));f=w/k;f.parent.mkdir(parents=True,exist_ok=True)
        for suffix,h in {'.lean':r['source'],**r['facets']}.items():
            a=(args.lower.resolve()/k).with_suffix(suffix);assert digest(a)==h
            if suffix=='.lean' or r['facets']['.olean']==new[n]['facets']['.olean']:
                shutil.copyfile(a,f.with_suffix(suffix))
    for n,r in new.items():
        k=Path(n.replace('.','/'));f=(w/k).with_suffix('.lean')
        if n in source_map:
            origin=source_map[n]
            if 'file' in origin: data=old(origin['file'])
            else:
                data=git('show',origin['pin']+':'+origin['path'])
                if 'member' in origin:
                    with tarfile.open(fileobj=io.BytesIO(data)) as a:data=a.extractfile(origin['member']).read()
            f.write_bytes(data)
        elif n.startswith('Patchelf.') and (not f.exists() or digest(f)!=r['source']):
            f.write_bytes(git('show',product+':lean/'+f.relative_to(w).as_posix()))
    run(['git','apply','-p1',p/'research.patch'])
    done=set()
    def build(n):
        if n in done:return
        r=new[n]
        for d in r['direct']:build(d)
        f=(w/Path(n.replace('.','/'))).with_suffix('.lean');k=f.relative_to(w);assert digest(f)==r['source']
        if args.bound and not f.with_suffix('.olean').exists():
            for suffix,h in r['facets'].items():
                donor=(args.bound.resolve()/k).with_suffix(suffix)
                assert digest(donor)==h;shutil.copyfile(donor,f.with_suffix(suffix))
        if not f.with_suffix('.olean').exists():run(['lean','-DwarningAsError=true','-o',k.with_suffix('.olean'),k])
        for s,h in r['facets'].items():assert digest(f.with_suffix(s))==h,(n,s)
        done.add(n)
    for n in ['Patchelf.Main','DirectPublication','BalancedPublication']:build(n)
    assert done==set(new)
    for n in ['Patchelf.Elf.DependencyEdit','Patchelf.CLI.Flags','Patchelf.Main','DirectPublication','BalancedPublication']:run(['leanchecker',n])
    run(['lean','-DwarningAsError=true','-o',w/'LegacyIdentity.olean','LegacyIdentity.lean'],p)
    run(['leanchecker','LegacyIdentity'])
    inputs=next(k for k in git('ls-tree','-r','--name-only','51db8f365').decode().splitlines() if k.endswith('cross-operations/direct-original/inputs.tar.gz'))
    xs=['add-needed-anchor.2','add-needed-anchor-stripped.2','ordinary.2','equal','different','short','duplicate-source','blocked','marked-cache','invalid','empty']
    with tarfile.open(fileobj=io.BytesIO(git('show','51db8f365:'+inputs))) as ar:
        for n in xs:(root/n).write_bytes(ar.extractfile(n).read())
    assert run(['lean','--run',p/'Run.lean',*xs],root)==(p/'results.log').read_bytes()
    for k,h in json.loads((p/'outputs.json').read_bytes()).items():assert digest(root/k)==h
    for n,extra in [('DirectCases',['equal','different','short','duplicate-source']),('JoinedBalancedCases',['different','short'])]:
        (root/(n+'.lean')).write_bytes(old(n+'.lean'));run(['lean','--run',n+'.lean',*xs[:3],*extra,'blocked','marked-cache'],root)
    reference=next(k for k in git('ls-tree','-r','--name-only','e2519b0e2').decode().splitlines() if k.endswith('shared-dispatch/on-912/outputs.json'))
    for k,h in json.loads(git('show','e2519b0e2:'+reference)).items():assert digest(root/k)==h
print('Bound normal and public statements, five kernels, 55 command files and 12 source predictions passed.')
