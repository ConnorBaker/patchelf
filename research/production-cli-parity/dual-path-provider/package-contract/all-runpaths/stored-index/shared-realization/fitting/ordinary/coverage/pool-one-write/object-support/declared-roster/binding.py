"""Construct the chosen declared-roster study in the existing object-support replay."""
import gzip
import hashlib
import json
import runpy
import shutil
import sys
from pathlib import Path

def artifact(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def bind(study, mode, d, upper, lower, product, parent, extras, sdk, run):
    nodes = json.loads(gzip.decompress((study/(mode+'.json.gz')).read_bytes()))
    sources = {}
    prefixes = {}
    def stem(n):
        return Path(*n.split('.'))
    for n in parent:
        p = stem(n)
        prefixes[n] = d if n in extras else lower if n.startswith('Patchelf.') else upper
        src = (product if n.startswith('Patchelf.') else prefixes[n])/p.with_suffix('.lean')
        sources[n] = src
    previous = [sources['Patchelf.Elf.'+n].read_text() for n in ('ClassObjects','MappedPathSet')]
    if mode == 'factored':
        # Lean resolves a module namespace through the first directory supplying it.
        for n,r in parent.items():
            p = stem(n)
            if prefixes[n] != d:
                (d/p).parent.mkdir(exist_ok=True,parents=True)
                shutil.copyfile(sources[n],d/p.with_suffix('.lean'))
                for ext in r['facets']:
                    shutil.copyfile(prefixes[n]/p.with_suffix(ext),d/p.with_suffix(ext))
                prefixes[n] = d
            sources[n] = d/p.with_suffix('.lean')
        run(['patch','-p1','-i',study/'factored/field-reader.patch'])
        compat = runpy.run_path(str(study/'factored/compatibility.py'))['observation']
        (d/'Compatibility.lean').write_text(compat(*previous))
    for n in ('DeclaredGeometry','DeclaredRoster','SourceRoleView','FactoredRoster','Compatibility'):
        if n not in nodes: continue
        p = stem(n).with_suffix('.lean')
        if n != 'Compatibility':
            shutil.copyfile((study/'factored' if n=='FactoredRoster' else study)/p,d/p)
        sources[n], prefixes[n] = d/p,d

    seen=set()
    def compile_node(n):
        if n not in nodes or n in seen: return
        for k in nodes[n]['direct']: compile_node(k)
        p = stem(n)
        assert artifact(sources[n]) == nodes[n]['sourceSHA'], n
        run([sdk/'lean','-DwarningAsError=true','-o',p.with_suffix('.olean'),p.with_suffix('.lean')])
        for ext,h in nodes[n]['facets'].items():
            assert artifact(d/p.with_suffix(ext)) == h, (n,ext)
        resolved = {prefixes[k]/stem(k).with_suffix('.olean'):k for k in prefixes}
        deps=run([sdk/'lean','--deps',p.with_suffix('.lean')],capture_output=True,text=True).stdout.splitlines()
        assert sorted(resolved[Path(x)] for x in deps if not Path(x).is_relative_to(sdk.parent)) == nodes[n]['direct'], n
        seen.add(n)
    for n in nodes: compile_node(n)
    leaf = 'FactoredRoster' if mode=='factored' else 'DeclaredRoster'
    mods = [n for n in ('DeclaredGeometry',leaf,'SourceRoleView','Patchelf.Elf.ClassObjects','Patchelf.Elf.MappedPathSet','Compatibility') if n in nodes]
    for n in ([leaf,'Compatibility'] if mode=='factored' else [leaf]): run([sdk/'leanchecker',n])
    (d/'Audited.lean').write_text((study/'audit.lean.in').read_text().replace('IMPORTS','\n'.join('import '+n for n in mods)).replace('MODULES',json.dumps(mods)))
    checked = run([sdk/'lean','-DwarningAsError=true','Audited.lean'],capture_output=True,text=True).stdout.strip()
    assert checked == 'std3 declarations '+('268' if mode=='factored' else '83'), checked
    (d/'ObjectCases.lean').write_text((d/'ObjectCases.lean').read_text()
        .replace('import JoinedObjects','import '+leaf)
        .replace('fromOriginalObjects src',('SingleSource.Factored.' if mode=='factored' else '')+'fromOriginalDeclared src'))

def added_object(study,d,sdk,run):
    run([sys.executable,study/'control.py','zstd.reference','zstd.added'])
    shutil.copyfile(study.parent.parent/'independent/object-roster/Roster.lean',d/'Ablation.lean')
    seen = run([sdk/'lean','--run','Ablation.lean','zstd','zstd.added'],capture_output=True,text=True).stdout.strip()
    assert seen == 'zstd.added worlds 5 roles 10 declared 123/124 supplied payloads equal true fresh InitialObjectMeaning equal false',seen
    print(seen,flush=True)

def zero_object(study,mode,d,sdk,run):
    run([sys.executable,study/'zero-size.py','z','z-zero'])
    if mode=='geometry':
        shutil.copyfile(study/'ZeroControl.lean',d/'ZeroControl.lean')
        cmd = [sdk/'lean','--run','ZeroControl.lean']
        expected='structural qualifier refused declared symbol table selection'
    else:
        run([sdk/'lean','--run','Reference.lean','z-zero'])
        cmd = [sdk/'lean','--run','ObjectCases.lean','z-zero']
        expected='accepted 5 worlds, all reference bytes and independently re-elected full object meanings agree'
    log = run(cmd,capture_output=True,text=True).stdout.strip()
    assert log==expected,log
    assert artifact(d/'z-zero.reference')=='c9f045eab89df0e1df2d2519db3a45b8c78200360222ea0ed11df7a9867c94a9'
    print('z-zero '+log,flush=True)

def structured_context(study,d,sdk,run):
    run([sys.executable,study/'marker.py','z','marker.whole','marker.short'])
    shutil.copyfile(study/'Marker.lean',d/'Marker.lean')
    output = run([sdk/'lean','--run','Marker.lean','marker.whole','marker.short'],capture_output=True,text=True).stdout.strip()
    assert output.splitlines() == [
        'marker.whole structured [(25, 184)] declared (25,184) false',
        'marker.short structured [] declared (25,184) true',
    ],output
    print(output,flush=True)
