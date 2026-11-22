"""Check the actual 2e cleanup equation, original qualifier and GNU file observations."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

P = Path(__file__).resolve().parent
parent = runpy.run_path(str(P.parent / 'replay.py'))
names = ['CleanPlan', 'ReifiedStored', 'EntrySource', 'EntryAcquire', 'Bridge', 'Cases']
pin = '2e420149f0cd3b22fda651b43552c7e8823ddc69'


def generated(work):
    historical = work / 'inherited'
    historical.mkdir()
    parent['historical'](historical)
    subprocess.run(['patch', '--silent', '-o', work/'ReifiedStored.lean', historical/'Stored.lean',
                    P/'reify.patch'], check=True)
    src = subprocess.check_output(['git', 'show', pin+':lean/Patchelf/Elf/MappedPathSet.lean'],
                                  cwd=parent['R']).decode()
    factor=work/'factor'
    fork=factor/'lean/Patchelf/Elf/MappedPathSet.lean'
    fork.parent.mkdir(parents=True)
    fork.write_text(src)
    subprocess.run(['patch','--silent','-p1','-i',P/'factor.patch'],cwd=factor,check=True)
    plan=fork.read_text().split('def cleanPlan (',1)[1].split('def cleanup (',1)[0]
    # The isolated proof file already opens StoredNeeded in its namespace.
    plan=plan.replace('Option (StoredNeeded.Words × List Span) →', 'Option (Words × List Span) →')
    (work/'CleanPlan.lean').write_text('import Patchelf.Elf.MappedPathSet\nopen Patchelf Elf ClassView StoredNeeded\n'
        'namespace Patchelf.Elf.ClassView.MappedPathSet\ndef cleanPlan ('+plan+(P/'PlanLaw.lean.in').read_text())
    shutil.copyfile(parent['HIST']/'EntrySource.lean',work/'EntrySource.lean')
    acquire = (parent['HIST']/'Acquire.lean').read_text().split('structure Fitted (',1)[0]
    (work/'EntryAcquire.lean').write_text(acquire.replace(' StoredNeeded CLI MappedPathSet',' StoredNeeded')+'end LicensedFitting\n')
    for n in ['Bridge','Cases','AuditClean']:
        shutil.copyfile(P/(n+'.lean'),work/(n+'.lean'))


def check(sdk, lower, work):
    ref = json.loads(gzip.decompress((P.parent/'bindings.json.gz').read_bytes()))
    sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    assert sha(sdk/'lean') == ref['lean']
    inherited = ref['main'] | ref['proof']
    for n, node in inherited.items():
        assert parent['four'](lower,n) == node['facets'], n
    generated(work)
    env = dict(os.environ, LEAN_PATH=str(work)+':'+str(lower), PATH=str(sdk)+':'+os.environ['PATH'])

    def run(*command, good=True):
        result = subprocess.run(command, cwd=work, env=env, text=True, capture_output=True)
        if (result.returncode == 0) != good:
            raise RuntimeError((command,result.returncode,result.stdout,result.stderr))
        return (result.stdout+result.stderr).strip()

    fork=work/'factor/lean'
    subprocess.run([sdk/'lean','-DwarningAsError=true','-o','Patchelf/Elf/MappedPathSet.olean',
                    'Patchelf/Elf/MappedPathSet.lean'],cwd=fork,
                   env=dict(env,LEAN_PATH=str(lower)), check=True)
    nodes = {}
    for n in names:
        file = n+'.lean'
        run(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',file)
        direct = []
        for f in map(Path,run(sdk/'lean','--deps',file).splitlines()):
            for path in [work,lower]:
                if f.is_relative_to(path) and f.suffix=='.olean':
                    direct.append('.'.join(f.relative_to(path).with_suffix('').parts))
                    break
        nodes[n] = dict(direct=sorted(direct),source=sha(work/file),facets=parent['four'](work,n),
                        physical=len((work/file).read_text().splitlines()))
    run(sdk/'leanchecker','--fresh','Bridge')
    audit = run(sdk/'lean','-DwarningAsError=true','AuditClean.lean')
    cases = work/'fixtures'
    cases.mkdir()
    runpy.run_path(str(P.parent/'cases.py'))['create'](cases)
    reference=json.loads(gzip.decompress((P.parent/'outcomes.json.gz').read_bytes()))['cases']
    results={}
    for owner, old in [(8,'sXXXXXX'),(16,'sampled')]:
        src=cases/f'watch-{owner}'
        for mode in ['SET','FORCE']:
            key=f'{owner}/bit/{mode.lower()}'
            out=cases/'dest'
            out.write_bytes(b'sentinel')
            trace=run(sdk/'lean','--run','Cases.lean',src,mode,old,out)
            assert sha(out)==reference[key]['sha']
            out.chmod(0o755)
            run(out)
            results[key]=dict(source=sha(src),destination=sha(out),trace=trace)
            out.write_bytes(b'sentinel')
            failed=run(sdk/'lean','--run','Cases.lean',src,mode,
                       'sampled' if owner==8 else 'sXXXXXX',out,good=False)
            assert 'different requested window' in failed and out.read_bytes()==b'sentinel'
    def cone(roots):
        graph=inherited|nodes
        seen=set(); stack=list(roots)
        while stack:
            x=stack.pop()
            if x not in seen:
                seen.add(x); stack.extend(graph[x]['direct'])
        return dict(modules=len(seen),physical=sum(graph[x]['physical'] for x in seen),
                    edges=sum(len(graph[x]['direct']) for x in seen))
    return dict(factor=dict(source=sha(fork/'Patchelf/Elf/MappedPathSet.lean'), facets=parent['four'](fork,'Patchelf.Elf.MappedPathSet')),
                modules=nodes,audit=audit,cases=results,cone=cone(['Bridge']),
                joint=cone(['Patchelf.Main','Original','Cases']),parentJoint=cone(['Patchelf.Main','Original']))


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('sdk',type=Path);ap.add_argument('lower',type=Path)
    ap.add_argument('--from-9bb',action='store_true')
    ap.add_argument('--record',type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-stored-cleanup-') as temp:
        root=Path(temp); lower=args.lower.resolve();sdk=args.sdk.resolve()
        if args.from_9bb:
            parentRoot=root/'parent';parentRoot.mkdir()
            parent['verify'](sdk,lower,parentRoot)
            lower=parentRoot/'lib'
        work=root/'bridge';work.mkdir()
        receipt=check(sdk,lower,work)
        if args.record:
            args.record.write_bytes(gzip.compress((json.dumps(receipt,indent=2,sort_keys=True)+'\n').encode(),mtime=0))
        else:
            assert receipt==json.loads(gzip.decompress((P/'bindings.json.gz').read_bytes()))
        print(receipt['audit'],receipt['cone'],receipt['joint'])
