#!/usr/bin/env python3
"""Rebuild frozen research sources; requires the pinned external mathlib/Lean SDK."""
import argparse, concurrent.futures, hashlib, json, os, pathlib, re, subprocess, tempfile
B = pathlib.Path(os.environ['INSERTION_FROZEN_BUNDLE']).resolve()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--parent',required=True,type=pathlib.Path,help='completed source-consistent parent build directory')
    ap.add_argument('--lake',required=True,type=pathlib.Path)
    ap.add_argument('--mathlib',required=True,type=pathlib.Path)
    ap.add_argument('--jobs',type=int,default=3)
    ap.add_argument('--root',action='append',help='Build only this root and its ancestors')
    ap.add_argument('--replay',action='store_true',help='Run the manifest public CLI case and verify its output')
    a=ap.parse_args(); a.lake=a.lake.resolve(); a.mathlib=a.mathlib.resolve()
    m=json.loads((B/'manifest.json').read_text()); mods=m['modules']
    for name,v in mods.items():
        p=B/v['file']; assert sha(p)==v['sha256'],f'source hash: {name}'
        imports=[t for line in p.read_text().splitlines() if re.match(r'^\s*import\s',line) for t in line.strip().split()[1:]]
        deps=sorted(t for t in imports if t in mods)
        assert deps==v['dependencies'],f'direct dependencies: {name}'
        assert all(t in mods or t.split('.')[0] in {'Init','Lean','Std','Batteries','Mathlib'} for t in imports),f'missing import: {name}'
    env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}}
    def external(cmd): return subprocess.check_output(cmd,cwd=a.mathlib,env=env,text=True).strip()
    assert external(['git','rev-parse','HEAD'])==m['mathlib_commit'],'mathlib revision mismatch'
    version=external([str(a.lake),'env','lean','--version'])
    assert m['lean_commit'] in version and m['lean_version'] in version,version
    external_paths=external([str(a.lake),'env','printenv','LEAN_PATH']).split(os.pathsep)
    assert not any((pathlib.Path(d)/(n.replace('.', '/')+'.olean')).exists()
                   for d in external_paths for n in mods), 'external directory contains project artifact'
    # A new empty directory for EVERY invocation; never consult inherited project artifacts.
    parent=a.parent.resolve(); previous=json.loads((parent/'input-manifest.json').read_text())
    prior=json.loads((parent/'result.json').read_text()); assert prior['status']=='pass'
    assert all(m[k]==previous[k] for k in ['lean_version','lean_commit','mathlib_commit']), 'external pins differ from parent'
    changed={n for n,v in mods.items() if n not in previous['modules'] or v['sha256']!=previous['modules'][n]['sha256']}
    affected=set(changed)
    while True:
        grown=affected|{n for n,v in mods.items() if set(v['dependencies']) & affected}
        if grown==affected: break
        affected=grown
    out=pathlib.Path(tempfile.mkdtemp(prefix='successor-',dir=B.parent)); (out/'olean').mkdir(); (out/'logs').mkdir()
    reused={}
    for n,v in mods.items():
        if n not in affected:
            old=prior['sources'][n]; assert old['source_sha256']==v['sha256']
            artifact=parent/'olean'/(n+'.olean'); assert sha(artifact)==old['artifact_sha256']
            (out/'olean'/(n+'.olean')).write_bytes(artifact.read_bytes());reused[n]=old
    (out/'input-manifest.json').write_text(json.dumps(m,indent=2)+'\n')
    (out/'source-reverse-plan.json').write_text(json.dumps({'parent':str(parent),'changed':sorted(changed),'affected':sorted(affected),'reused_whole_transitive_source_identical':sorted(reused)},indent=2)+'\n')
    env['LEAN_PATH']=str(out/'olean')
    selected=set()
    def visit(n):
        assert n in mods,n
        if n not in selected:
            selected.add(n)
            for d in mods[n]['dependencies']: visit(d)
    roots=a.root or m['roots']
    for n in roots: visit(n)
    def run(cmd,log):
        p=subprocess.run(cmd,cwd=a.mathlib,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        log.write_text(p.stdout)
        if p.returncode or 'warning:' in p.stdout: raise RuntimeError(f'{log}: exit {p.returncode}; warnings also reject')
        return p.stdout
    def lean(args): return [str(a.lake),'env','lean','-DmaxHeartbeats=200000',*args]
    def build(n):
        v=mods[n]; src=B/v['file']; artifact=out/'olean'/(n+'.olean'); artifact.parent.mkdir(parents=True,exist_ok=True)
        run(lean(['-R',str(B/'sources'),'-o',str(artifact),str(src)]),out/'logs'/(n+'.compile.log'))
        audit=out/(n+'.audit.lean')
        audit.write_text('import Lean\nimport '+n+'\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  let some idx := env.getModuleIdx? `'+n+' | throwError "module absent"\n  for (decl, _) in env.constants.toList do\n    if env.getModuleIdxFor? decl == some idx then\n      logInfo m!"BUNDLE_OWNED {decl}"\n      elabCommand (← `(#print axioms $(mkIdent decl)))\n')
        log=run(lean([str(audit)]),out/'logs'/(n+'.audit.log'))
        axioms={x.strip() for group in re.findall(r'depends on axioms: \[([^]]*)\]',log) for x in group.split(',')}
        assert axioms<={'propext','Classical.choice','Quot.sound'},(n,axioms)
        owned=log.count('BUNDLE_OWNED ')
        if v['owned'] is not None: assert owned==v['owned'],(n,owned,v['owned'])
        return {'source_sha256':v['sha256'],'artifact_sha256':sha(artifact),'owned':owned,'axioms':sorted(axioms),'dependencies':v['dependencies']}
    done={n:v for n,v in reused.items() if n in selected}; pending=set(selected)-done.keys(); active={}
    print(f'Source-reverse build {out}; {len(selected)} selected, {len(pending)} fresh, {len(done)} whole-transitive-source-identical reused',flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
        while pending or active:
            for n in sorted(pending):
                if len(active)>=a.jobs: break
                if set(mods[n]['dependencies'])<=done.keys(): active[pool.submit(build,n)]=n
            pending-=set(active.values())
            if not active: raise RuntimeError('dependency cycle')
            completed,_=concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)
            for f in completed:
                n=active.pop(f); done[n]=f.result(); print(f'PASS {len(done)}/{len(selected)} {n}',flush=True)
                (out/'checkpoint.json').write_text(json.dumps(done,indent=2)+'\n')
    mains=set(m['main_modules']) & selected
    for label,group in [('theorems',selected-mains)]+[(n,(selected-mains)|{n}) for n in sorted(mains)]:
        joint=out/('BundleJoint-'+label+'.lean')
        joint.write_text(''.join('import '+n+'\n' for n in sorted(group)))
        run(lean([str(joint)]),out/'logs'/('joint-'+label+'.log'))
    report={'status':'pass','modules':len(done),'owned':sum(v['owned'] for v in done.values()),'lean':version,'sources':done}
    if a.replay:
        fixture=B/m['fixture']['file']; assert sha(fixture)==m['fixture']['sha256']
        report['cli_outputs']={}
        for case in m['cli_cases']:
            assert case['module'] in selected,'CLI module is not selected'
            target=out/(case['name']+'-output.elf')
            args=[s.format(input=str(fixture),output=str(target)) for s in case['arguments']]
            run(lean(['--run',str(B/mods[case['module']]['file']),*args]),out/'logs'/('cli-'+case['name']+'.log'))
            assert sha(target)==case['expected_output_sha256'],'CLI output mismatch: '+case['name']
            report['cli_outputs'][case['name']]=sha(target)
    (out/'result.json').write_text(json.dumps(report,indent=2)+'\n')
    print('PASS '+str(out/'result.json'),flush=True)
if __name__=='__main__': main()
