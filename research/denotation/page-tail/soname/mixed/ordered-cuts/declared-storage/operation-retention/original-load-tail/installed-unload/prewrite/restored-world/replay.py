"""Replay the source-to-restored-world theorem with the bound original native/VM inputs."""
from pathlib import Path
import argparse,gzip,hashlib,json,os,runpy,shutil,subprocess,tempfile
HERE=Path(__file__).resolve().parent
PREVIOUS=runpy.run_path(str(HERE.parent/'replay.py'))
NORMAL=HERE.parents[4]/'normal-native-d11194a45/main.json.gz'
VARIANTS=HERE.parents[3]/'typed-add/bindings.json.gz'
PRODUCT='7558cd19ac1d9c07e70bc164912b93579b90c236'
EXTRA=['Patchelf.Elf.Tactic.SpliceSimprocAttr','Patchelf.Elf.Tactic.SpliceSimproc','Patchelf.Elf.ByteRoundtrip']
OWNED=['LoadTail','Point','Forecast','RestoredWorld','Controls']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rel(n):return Path(*n.split('.')).with_suffix('.lean')
def read(p):return json.loads(gzip.decompress(p.read_bytes()))
def execute(sdk,donor,libz,repo,workspace):
    normal=read(NORMAL)
    assert sha(sdk/'lean')==normal['sdk']['lean']
    [changed]=[v['changed'] for v in read(VARIANTS).values() if v['revision']==PRODUCT]
    inherited=normal['modules']|changed
    prefix=workspace/'lib';prefix.mkdir()
    for n,m in inherited.items():
        before=donor/rel(n);dst=prefix/rel(n);dst.parent.mkdir(exist_ok=True,parents=True)
        for suff,digest in m['facets'].items():
            old,new=before.with_suffix(suff),dst.with_suffix(suff)
            assert sha(old)==digest
            if old.stat().st_dev==new.parent.stat().st_dev:os.link(old.resolve(),new)
            else:shutil.copyfile(old,new)
        src=before
        if src.exists(): shutil.copyfile(src,dst)
        elif not n.startswith('Cli'):
            dst.write_bytes(subprocess.check_output(['git','-C',repo,'show',PRODUCT+':lean/'+str(rel(n))]))
        assert sha(dst)==m.get('sourceSHA',m.get('source')),n
    for n in EXTRA:
        p=prefix/rel(n);p.parent.mkdir(exist_ok=True,parents=True)
        p.write_bytes(subprocess.check_output(['git','-C',repo,'show',PRODUCT+':lean/'+str(rel(n))]))
    for n in OWNED:
        directory=HERE.parents[2] if n in ('LoadTail','Point') else HERE.parent if n=='Forecast' else HERE
        shutil.copyfile(directory/rel(n),prefix/rel(n))
    env=os.environ|{'PATH':str(sdk)+os.pathsep+os.environ['PATH'],'LEAN_PATH':str(prefix)}
    def run(*cmd):return subprocess.check_output(cmd,env=env,cwd=prefix,text=True).strip()
    for n in [*EXTRA,*OWNED]:run(sdk/'lean','-DwarningAsError=true','-o',rel(n).with_suffix('.olean'),rel(n))
    run(sdk/'leanchecker','RestoredWorld')
    audit=(HERE.parent/'Audit.lean').read_text().replace('import Forecast','import RestoredWorld').replace('`Forecast,`LoadTail,`Point','`RestoredWorld,`Forecast,`LoadTail,`Point')
    (prefix/'AuditRestored.lean').write_text(audit)
    audited=run(sdk/'lean','-DwarningAsError=true','AuditRestored.lean')
    allmod={}
    def visit(n):
        if n in allmod:return
        p=prefix/rel(n)
        deps=[]
        for name in run(sdk/'lean','--deps',rel(n)).splitlines():
            f=Path(name)
            if f.is_relative_to(prefix): deps.append('.'.join(f.relative_to(prefix).with_suffix('').parts))
            else:assert f.is_relative_to(sdk.parent/'lib/lean'),f
        if n in inherited:assert set(deps)==set(inherited[n]['direct']),n
        allmod[n]={'lines':len(p.read_bytes().splitlines()),'source':sha(p),'edges':deps,
            'facets':{ext:sha(p.with_suffix(ext)) for ext in ['.olean','.olean.private','.olean.server','.ir'] if p.with_suffix(ext).is_file()}}
        for d in deps:visit(d)
    for n in ['Forecast','RestoredWorld','Patchelf.Main','Controls']:visit(n)
    def cone(*roots):
        seen=set()
        def go(n):
            if n in seen:return
            seen.add(n)
            for c in allmod[n]['edges']:go(c)
        for n in roots:go(n)
        return [len(seen),sum(allmod[n]['lines'] for n in seen),sum(len(allmod[n]['edges']) for n in seen)]
    costs={','.join(rs):cone(*rs) for rs in [('Forecast',),('RestoredWorld',),('Patchelf.Main',),('Patchelf.Main','Forecast'),('Patchelf.Main','RestoredWorld'),('Controls',)]}
    prior=json.loads((HERE.parent/'results.json').read_text())['runs'];cases={}
    for label,data in PREVIOUS['originals'](libz.read_bytes()):
        original=workspace/label;original.write_bytes(data)
        for spelling,request in [('provider',PREVIOUS['REQUEST'])]+([('duplicate','libc.so.6')] if label=='stock' else []):
            dest=workspace/(label+'-'+spelling)
            records=run(sdk/'lean','-DwarningAsError=true','--run','Controls.lean',original,request,dest).splitlines()
            images={a.name[len(dest.name)+1:]:sha(a) for a in dest.parent.glob(dest.name+'-*') if a.suffix in ('.raw','.out')}
            earlier=prior[dest.name]
            assert sha(original)==earlier['source']
            for mode,alternative in [('compact','ordinary'),('separate','separate')]:
                assert images[mode+'-actual.out']==earlier['endpoints'][alternative]['sha256']
                for use in ['main','opened']:
                    row=next(l for l in records if l.startswith(mode+' actual '+use+':'))
                    assert ('law=ok,' in row)==(label in ('stock','gap-zero'))
                    assert 'identicalWorld=true, pht=true' in row
            if label=='stock':
                assert all(('identicalWorld=false, pht=false' in l) for l in records if ' collision ' in l)
                assert all(('identicalWorld=true, pht=true' in l and 'law=refused' in l) for l in records if ' equal ' in l)
            cases[dest.name]={'original':sha(original),'requests':request,'records':records,'images':images}
    return {'revision':PRODUCT,'sdk':sha(sdk/'lean'),'inherited':len(inherited),'modules':allmod,'costs':costs,'audit':audited,'cases':cases}
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    for k in ['sdk','donor','libz','repo']:a.add_argument('--'+k,type=Path,required=True)
    a.add_argument('--save',action='store_true');p=a.parse_args()
    with tempfile.TemporaryDirectory(prefix='elf-restored-world-') as d:
        result=execute(*(getattr(p,k).resolve() for k in ['sdk','donor','libz','repo']),Path(d))
    f=HERE/'bindings.json.gz'
    if p.save:f.write_bytes(gzip.compress(json.dumps(result,sort_keys=True,separators=(',',':')).encode(),mtime=0))
    else:assert result==read(f)
    print(result['costs'],result['audit'])
