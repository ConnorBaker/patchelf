"""Compile the general original-file theorem against the selected distribution."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
resident = here.parent.parent
geometry = resident / 'geometry'
repo = next(p for p in here.parents if (p / 'editor/proofs').is_dir())
sys.path.insert(0, str(geometry))
geometry_reader = runpy.run_path(str(geometry / 'replay.py'))['original_reader']

def run(args, **kw):
    return subprocess.run(args, check=True, **kw)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def patch(work, source, target=None, strip=0):
    args = ['patch', '--batch', '--fuzz=0']
    run(args + ([target] if target else [f'-p{strip}']) + ['-i', source], cwd=work)

def stage(root, editor):
    for f in (editor / 'Editor').rglob('*.lean'):
        dest = root / f.relative_to(editor)
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(f, dest)
    shutil.copyfile(editor / 'Main.lean', root / 'Main.lean')
    for d in [editor/'proofs', geometry, here.parent, here]:
        for f in d.glob('*.lean'):
            shutil.copyfile(f, root / f.name)
    for n in ['Resident', 'Winner', 'Finish', 'Projected', 'File']:
        shutil.copyfile(resident / (n+'.lean'), root / (n+'.lean'))
    shutil.copyfile(resident.parents[2] / 'object-frame/marker/View.lean', root/'View.lean')
    patch(root, resident/'io.patch')
    patch(root, repo/'research/compact-editor/needed-listing/named-path/release/reference-acquisition/resident.patch',
          'Projected.lean')
    patch(root, geometry/'word.patch')
    # Use the published, independently checked geometry reference on intact Editor.Dynamic.
    with TemporaryDirectory(dir=root.parent) as name:
        temp = Path(name)
        (temp/'editor/Editor').mkdir(parents=True)
        for module in ['Versions','Dynamic']:
            shutil.copyfile(editor/f'Editor/{module}.lean', temp/f'editor/Editor/{module}.lean')
        patch(temp, resident/'version-sites/staged.patch', strip=1)
        (root/'VersionSurface.lean').write_text((temp/'editor/Editor/Versions.lean').read_text()
                                                 .replace('Editor.Versions','Editor.VersionSurface'))
        patch(temp/'editor', geometry/'reader.patch')
        geometry_reader(root, (temp/'editor/Editor/Dynamic.lean').read_text())
        # Definitionally compare the exported model with both actual factored runtime patches.
        # This sibling compilation does not supply imports to the shipping proof.
        patch(temp/'editor', here.parent/'reader.patch')
        path=temp/'editor/Editor/Dynamic.lean'
        text=path.read_text()
        model=(here/'ReaderBridge.lean').read_text()
        model=model[model.index('def Image.operandAbi '):model.index('private def Image.symAcc ')]
        end=text.rindex('end Editor.Dynamic')
        path.write_text(text[:end]+'namespace ProofModel\nopen Editor Editor.Header Acquisition\n'+model+
            'end ProofModel\nexample (v : Image) (size : Nat) : Image.operandQuery v size = '+
            'ProofModel.Image.factored v size := by rfl\n'+text[end:])
        run(['lean','-DwarningAsError=true','Editor/Dynamic.lean'],cwd=temp/'editor',
            env=dict(os.environ,LEAN_PATH=str(root)))
    for n in ['Optic','Sites','Evaluation','Compat','After']:
        text=(resident/f'version-sites/{n}.lean').read_text().replace('import Editor.Versions','import VersionSurface')
        (root/f'{n}.lean').write_text(text.replace('Header Versions','Header VersionSurface')
            .replace('Editor.Versions.','Editor.VersionSurface.').replace('import Legacy','import Editor.Versions')
            .replace('Editor.LegacyVersions.','Editor.Versions.'))
    reference = set('Image.operandAbi Image.dynamicOperands Image.symbolOperands Image.operandTable versionOperands Image.versionOperandsAt'.split())
    for n in ['NumericSource','DynamicMapped','MappedVersions','MappedOperands']:
        f=root/f'{n}.lean'
        def expose(m):
            return 'open private '+' '.join(x for x in m[1].split() if x not in reference)+' from Editor.Dynamic'
        text=re.sub(r'open private ([\w. \n]+?) from Editor.Dynamic',expose,f.read_text())
        f.write_text('import ReaderBridge\n'+text.replace('    unfold Image.operandQuery',
            '    rw [operandQuery_factored]\n    unfold Image.factored'))

def replay(work, warm, battery, release, returns):
    interfaces=json.loads((here/'release.json').read_text())
    if release=='a7':
        delta=json.loads((here/'release-a7.json').read_text())
        for k in ['sources','oleans']: interfaces[k].update(delta.pop(k))
        interfaces.update(delta)
    pin=interfaces['release']
    run(['tar','-x'], cwd=work, input=run(['git','-C',repo,'archive',pin,'editor'],capture_output=True).stdout)
    editor=work/'editor'
    if warm is None:
        run(['lake','build','Editor','patchelf'],cwd=editor)
    product=warm or editor
    facets=product/'.lake/build/lib/lean'
    binary=product/'.lake/build/bin/patchelf'
    if battery is None:
        battery=product/'proofs/.lake/packages/batteries'
        if not (battery/'.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean').is_file():
            run(['lake','-d','proofs','build','Batteries.Tactic.OpenPrivate'],cwd=product)
    assert run(['git','-C',battery,'rev-parse','HEAD'],capture_output=True,text=True).stdout.strip()==json.loads(
        (editor/'proofs/lake-manifest.json').read_text())['packages'][0]['rev']
    assert digest(binary)==interfaces['native'], binary
    assert run(['lean','--version'],capture_output=True,text=True).stdout.strip()==interfaces['sdk']
    for name, sha in interfaces['oleans'].items():
        assert digest(facets/name)==sha, name
    root=work/'proof';root.mkdir()
    shutil.copytree(facets, root, dirs_exist_ok=True)
    stage(root,editor)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(root),str(battery/'.lake/build/lib/lean')]))
    closures={}
    def build(n):
        if n in closures:return closures[n]
        f=root/(n.replace('.','/')+'.lean')
        if not f.is_file():return set()
        parents=set()
        for line in f.read_text().splitlines():
            if line.startswith('import '):
                for dep in line.split()[1:]:parents.update(build(dep))
        if n not in {'Main'} and (not n.startswith('Editor.') or n=='Editor.DynamicPrefixProof'):
            rel=f.relative_to(root)
            run(['lean','-DwarningAsError=true','-DmaxHeartbeats=1500000','-o',rel.with_suffix('.olean'),rel],cwd=root,env=env)
        closures[n]=parents | {n}
        return closures[n]
    union=build('Shipping')
    for n in union:
        f=root/(n.replace('.','/')+'.lean')
        assert digest(f)==interfaces['sources'][n],n
    assert union==set(interfaces['sources'])
    for n in ['Main','SourceFile','Audit','Shipping']:
        print(n,len(closures[n]),sum(len((root/(m.replace('.','/')+'.lean')).read_bytes().splitlines()) for m in closures[n]),flush=True)
    run(['leanchecker','--fresh','Shipping'],cwd=root,env=env)
    run([sys.executable,'-B',resident/'package-review.py',binary,pin],cwd=root,env=env)
    if returns:runpy.run_path(str(here/'returned.py'))['check'](root,binary,env)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--return-writes',action='store_true',help='also check the direct witnessed-writes option')
    p.add_argument('--release',choices=['7b','a7'],default='a7')
    p.add_argument('--warm-editor',type=Path,help='verify and reuse a previously built selected distribution')
    p.add_argument('--batteries',type=Path,help='verified pinned checkout with Batteries.Tactic.OpenPrivate compiled')
    a=p.parse_args()
    with TemporaryDirectory(prefix='patchelf-shipping-reader-') as tmp:
        replay(Path(tmp), a.warm_editor.resolve() if a.warm_editor else None, a.batteries.resolve() if a.batteries else None, a.release, a.return_writes)
