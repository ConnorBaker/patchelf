"""Rebuild and kernel-check the two leaves on a hash-bound flat product and proof tree, then replay four candidates."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
NATIVE = HERE.parent/'native-6873e3f04/main.json.gz'
SDK_MODULE = '4.29.1'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def graph(sdk, roots, env):
    product = json.loads(gzip.decompress(NATIVE.read_bytes()))['modules']
    def locate(name):
        rel = Path(*name.split('.')).with_suffix('.lean')
        return next(r/rel for r in roots if (r/rel).is_file())
    def read(name):
        src = locate(name)
        direct = []
        deps = subprocess.check_output([sdk/'lean','--deps',src],cwd=src.parent,env=env,text=True)
        for d in deps.splitlines():
            dep = Path(d).resolve()
            hits = [r for r in roots if r in dep.parents]
            if not hits:
                assert sdk.parent/'lib/lean' in dep.parents, dep
                continue
            root = max(hits,key=lambda p:len(p.parts))
            assert dep.suffix == '.olean', dep
            depname = '.'.join(dep.relative_to(root).with_suffix('').parts)
            assert locate(depname).with_suffix('.olean') == dep, (name,dep)
            direct.append(depname)
        facets = {s:sha(src.with_suffix(s)) for s in ('.olean','.olean.server','.olean.private','.ir') if src.with_suffix(s).exists()}
        record = dict(direct=sorted(set(direct)),sourceSHA=sha(src),facets=facets,physical=len(src.read_bytes().splitlines()))
        if name.startswith('Patchelf.'):
            rel = Path('lean',*name.split('.')).with_suffix('.lean')
            repo = subprocess.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip()
            assert src.read_bytes() == subprocess.check_output(['git','-C',repo,'show','6873e3f040aa5ef8ba8137538be337e4e7ffcfdc:'+str(rel)]), name
        if name in product:
            old = product[name]
            for key in ['facets','sourceSHA','physical','direct']:
                assert (sorted(old[key]) == sorted(record[key]) if key == 'direct' else old[key] == record[key]), (name,key)
        return name,record
    seen = {}
    frontier = {'Residual','Case'}
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        while frontier:
            layer = dict(pool.map(read,sorted(frontier)))
            seen.update(layer)
            frontier = {d for row in layer.values() for d in row['direct']} - seen.keys()
    def cone(name):
        c=set()
        def visit(n):
            if n in c: return
            c.add(n)
            for d in seen[n]['direct']: visit(d)
        visit(name)
        return dict(modules=len(c),physical=sum(seen[n]['physical'] for n in c),directEdges=sum(len(seen[n]['direct']) for n in c))
    return {k:cone(k) for k in ('PreparedRoles','Residual','Case','Patchelf.CLI.Flags')}, seen

def run(args):
    sdk=args.sdk.resolve()
    previous = None if args.record else json.loads((HERE/'results.json').read_text())
    sha_native=sha(NATIVE)
    assert 'version '+SDK_MODULE in subprocess.check_output([sdk/'lean','--version'],text=True)
    if previous: assert previous['nativeLedgerSHA256'] == sha_native
    base=runpy.run_path(str(HERE.parents[1]/'replay.py'))
    assert sha(args.installed)==base['SOURCE']
    original=base['zero_comment'](args.installed.read_bytes())
    roots=[args.proof.resolve(), args.product.resolve()]
    with tempfile.TemporaryDirectory(prefix='patchelf-contract-') as tmp:
        work=Path(tmp).resolve(); roots.insert(0,work)
        env=os.environ|dict(LEAN_PATH=os.pathsep.join(map(str,roots)),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
        def cmd(*c):
            return subprocess.check_output(c,cwd=work,env=env,text=True,stderr=subprocess.STDOUT)
        for name in ('Residual','Case'):
            shutil.copyfile(HERE/(name+'.lean'),work/(name+'.lean'))
            assert not cmd(sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',name+'.olean',name+'.lean')
            assert not cmd(sdk/'leanchecker',name)
        audit=cmd(sdk/'lean','-DwarningAsError=true',HERE/'Audit.lean').strip()
        costs, manifest=graph(sdk,roots,env)
        data={}
        for offset in [40,43]:
            n=str(offset)
            (work/n).write_bytes(base['with_os'](original,offset,1))
            assert not cmd(sdk/'lean','--run','Case.lean',n,'dispatch')
            flip=cmd(sys.executable,HERE/'flip.py',n+'.actual',n+'.flags').strip()
            actual=(work/(n+'.actual')).read_bytes(); altered=(work/(n+'.flags')).read_bytes()
            assert len(actual)==len(altered) and [i for i,(x,y) in enumerate(zip(actual,altered)) if x!=y]==[1045593]
            row=dict(sourceSHA=sha(work/n),actualSHA=sha(work/(n+'.actual')),alteredSHA=sha(work/(n+'.flags')),flip=flip)
            earlier=cmd(sdk/'lean','--run','Case.lean',n,'earlier').splitlines()
            assert earlier == ['source body 1103584/1103584, nonzero holes 0, checked mode == preferred true','stored-mode true; body == preferred true; direct check same true; preferred == actually written '+str(offset==43).lower()+'; numeric true']
            row['earlier']=earlier
            for mode in ('original','flags'):
                log=cmd(sdk/'lean','--run','Case.lean',n,mode).splitlines()
                positive=mode=='original'
                assert log[1] == 'normalized request true, retained numeric policies '+str(positive).lower()
                assert log[2] == 'retained relocations ok, initial objects ok, version needs ok'
                assert log[3] == ('construction check ok' if positive else 'construction check error: retained dynamic policy changed')+', typed and cache check ok'
                assert log[4] == 'prepareFlagFile ok, preparePathOrNeeded ok'
                written=sha(work/(n+'.'+mode+'.prepared'))
                assert written==row['actualSHA' if positive else 'alteredSHA']
                row[mode]=dict(lines=log,preparedSHA=written)
            data[n]=row
        result=dict(source='6873e3f040aa5ef8ba8137538be337e4e7ffcfdc',sdk=SDK_MODULE,nativeLedgerSHA256=sha_native,costs=costs,allOwnedAudit=audit,cases=data)
        bound=HERE/'bindings.json.gz'
        if args.record:
            assert not bound.exists() and not (HERE/'results.json').exists()
            bound.write_bytes(gzip.compress(json.dumps(manifest,sort_keys=True).encode(),mtime=0))
            (HERE/'results.json').write_text(json.dumps(result,indent=2)+'\n')
        else:
            assert result==previous and manifest==json.loads(gzip.decompress(bound.read_bytes()))
        print(audit, costs, sep='\n')
        print('Two actual flagFile outputs, four supplied preparations and their exact writes verified.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('sdk','product','proof','installed'): p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--record',action='store_true',help=argparse.SUPPRESS)
    run(p.parse_args())
