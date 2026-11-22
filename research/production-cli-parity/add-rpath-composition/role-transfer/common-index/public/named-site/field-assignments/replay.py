"""Replay on a bound 8d616f014 file-result LEAN_PATH. Rechecks one product module without a native build."""
import argparse, gzip, hashlib, json, os, runpy, shutil, struct, subprocess, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FILE = HERE.parent / 'file-result'
FRESH = HERE.parent.parent / 'fresh-roles'
MODULES = ['Reduced','Model','Join','ActualCaller','Published','Cases','Run','Time']

def ledger(path): return json.loads(gzip.decompress(path.read_bytes()))
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def closure(g,*roots):
    result=set()
    def visit(m):
        if m not in result:
            result.add(m)
            for child in g[m]['direct']: visit(child)
    for m in roots: visit(m)
    return result

def run(sdk, parents, stage):
    before=ledger(FILE/'verified.json.gz')
    base=ledger(HERE.parent/'bindings.json.gz')['roster'] | ledger(FRESH/'named.json.gz')['modules'] | before['graph']
    need=closure(base,'Patchelf.Main','FileResult')
    assert (len(need),sha(sdk/'lean'))==(216,before['sdk'])
    def locate(n):
        relative=Path(n.replace('.','/')+'.lean')
        return next(d/relative for d in parents if (d/relative).exists())
    for n in need:
        f=locate(n);row=base[n]
        assert sha(f)==row['source'],n
        for ext,h in row['facets'].items(): assert sha(f.with_suffix(ext))==h,(n,ext)
    # Verify the only manually copied declaration in the alternate against its real product.
    flags=locate('Patchelf.CLI.Flags').read_text()
    start=flags.index('def storedRoleAppend')
    body=flags[start:flags.index('\ndef flagFile',start)]
    assert body.replace('def storedRoleAppend','def ordinary').replace('← storedFromPlan src','← fromPlan src') in (HERE/'Reduced.lean').read_text()
    roots=[stage,*parents]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,roots)),PATH=str(sdk)+':'+os.environ['PATH'])
    for k in ['LD_AUDIT','LD_PRELOAD','LD_LIBRARY_PATH','PATCHELF_DEBUG']:env.pop(k,None)
    def call(*args,cwd=stage,check=True):
        return subprocess.run(args,cwd=cwd,env=env,check=check,capture_output=True,text=True)
    def lean(*args,**opts): return call(sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000',*args,**opts)
    added={}
    for n in MODULES:
        f=stage/(n+'.lean');shutil.copyfile(HERE/f.name,f)
        lean('-o',n+'.olean',f.name)
        imports=lean('--deps',f.name).stdout.splitlines()
        direct=sorted({'.'.join(Path(i).relative_to(d).with_suffix('').parts) for i in imports for d in roots if Path(i).is_relative_to(d) and not any(Path(i).is_relative_to(q) and q.is_relative_to(d) and q!=d for q in roots)})
        added[n]={'source':sha(f),'physical':len(f.read_bytes().splitlines()),'direct':direct,
                  'facets':{e:sha(f.with_suffix(e)) for e in ('.olean','.ir','.olean.server','.olean.private') if f.with_suffix(e).exists()}}
    # Compile the proposed four-line net product hunk, then check its exact body
    # against the published comparator without mixing changed and stale imports.
    probe=stage/'one'; target=Path('Patchelf/Elf/MappedPathSet.lean')
    (probe/target).parent.mkdir(parents=True)
    old=locate('Patchelf.Elf.MappedPathSet')
    shutil.copyfile(old,probe/target)
    call('patch','-s','-p1','-i',HERE/'shared.patch',cwd=probe)
    lean('-o',target.with_suffix('.olean'),target,cwd=probe)
    changed=(probe/target).read_text()
    start=changed.index('def storedFromPlan')
    body=changed[start:changed.index('\ndef stored (src',start)]
    proof='import Reduced\nopen Patchelf Elf ClassView StoredNeeded MappedPathSet CLI\nnamespace Rebind\n'+body+'\n'
    (stage/'Shared.lean').write_text(proof+(HERE/'SharedProof.txt').read_text()+'end Rebind\n')
    lean('-o','Shared.olean','Shared.lean');call(sdk/'leanchecker','Shared')
    shared={'patch':sha(HERE/'shared.patch'),'source':sha(probe/target),'olean':sha((probe/target).with_suffix('.olean')),
            'physicalBefore':len(old.read_bytes().splitlines()),'physicalAfter':len(changed.splitlines()),
            'correspondence':sha(stage/'Shared.lean'),'correspondenceOlean':sha(stage/'Shared.olean')}
    for n in ['Model','Published']:call(sdk/'leanchecker',n)
    mods=','.join('`'+n for n in MODULES)
    for n in ['Published','Cases','Run','Time']:
        (stage/'Audit.lean').write_text(f'import {n}\nimport Lean\nopen Lean Elab Command\nrun_elab do\n'
            '  let e ← getEnv\n  for (n,_) in e.constants.toList do\n    let some i := e.getModuleIdxFor? n | continue\n'
            f'    if [{mods}].contains e.header.moduleNames[i]! then\n'
            '      let a ← Lean.collectAxioms n\n      unless a.all ([``propext,``Quot.sound,``Classical.choice].contains ·) do throwError m!"{n} {a}"\n')
        lean('Audit.lean')
    fixtures=stage/'fixtures';runpy.run_path(str(FRESH/'replay.py'))['fixtures'](fixtures)
    data=bytearray((fixtures/'common').read_bytes());assert struct.unpack_from('<Q',data,65248)==(29,)
    struct.pack_into('<Q',data,65248,15);(fixtures/'retag').write_bytes(data)
    names=['common','partial','alias0','alias1','retag']
    cases=lean('--run',stage/'Cases.lean',*names,cwd=fixtures).stdout.splitlines()
    results={}
    for name in names:
        p=fixtures/name;dest=fixtures/(name+'.out');dest.write_bytes(b'sentinel\n')
        ans=lean('--run',stage/'Run.lean',name,dest.name,cwd=fixtures,check=False)
        reference=before['cases']['common' if name=='retag' else name]
        if name!='retag':assert sha(p)==reference['source'],name
        assert ans.returncode==reference['cli'][0],name
        if ans.returncode==0: assert sha(dest)==reference['actual'] and dest.read_bytes()==(fixtures/(name+'.sparse')).read_bytes(),name
        else: assert dest.read_bytes()==b'sentinel\n' and reference['cli'][2].removeprefix('patchelf: ').strip() in ans.stderr,name
        results[name]={'source':sha(p),'exit':ans.returncode,'bytesOrSentinel':sha(dest),'stderr':ans.stderr.strip()}
    graph=base|added
    def cost(*ms):
        ns=closure(graph,*ms)
        return [len(ns),sum(graph[n]['physical'] for n in ns),sum(len(graph[n]['direct']) for n in ns)]
    costs={'+'.join(ms):cost(*ms) for ms in [['Patchelf.Main','FileResult'],['Published'],['Patchelf.Main','Published'],['Patchelf.Main','Published','Cases','Run','Time']]}
    return {'product':before['product'],'kernelRoots':['Model','Published'],'sharedProductExperiment':shared,'modules':added,'costs':costs,'cases':cases,'actualPublic':results}

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('sdk',type=Path)
    source=ap.add_mutually_exclusive_group(required=True)
    source.add_argument('--parents',help='Colon-separated verified file-result Lean paths')
    source.add_argument('--product',type=Path,help='Materialize the earlier file-result proof from an authenticated flat 8d6 product')
    a=ap.parse_args(); sdk=a.sdk.resolve()
    with tempfile.TemporaryDirectory(prefix='field-add-') as t:
        root=Path(t); stage=root/'comparison';stage.mkdir()
        if a.parents:
            parents=[Path(p).resolve() for p in a.parents.split(os.pathsep)]
        else:
            parent=root/'parent';parent.mkdir();product=a.product.resolve()
            receipt=runpy.run_path(str(FILE/'replay.py'))['run'](sdk,product,parent,None)
            assert receipt==ledger(FILE/'verified.json.gz')
            parents=[parent/'upper',parent/'fresh',product]
        result=run(sdk,parents,stage)
        assert result==json.loads((HERE/'verified.json').read_text())
        print(json.dumps(result['costs'],indent=2))
