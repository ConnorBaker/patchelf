"""Check the retirement meanings at the paired-write candidate with its SDK on PATH."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

repo,editor = (Path(a).resolve() for a in sys.argv[1:])
current = (editor/'Editor/Dynamic.lean').read_bytes()
assert sha256(current).hexdigest() == '782f24312d9e3f4a944009242862996c77e857c888b288ebe24583cce1d32252'
original = subprocess.check_output(['git','-C',repo,'show','fd0e939c8d:editor/Editor/Dynamic.lean'],text=True)
prior = original[original.index('private def detached ('):original.index('def realize (')]
for old,new in [('PathEffect','PriorPathEffect'),('releasedViews','priorReleasedViews'),('finalViews','priorFinalViews'),('detached','priorDetached')]:
    prior = prior.replace(old,new)
selected = subprocess.check_output(['git','-C',repo,'show','a4d63af43:editor/Editor/Dynamic.lean'],text=True)
retire = selected[selected.index('private def retire ('):selected.index('/-- Interpret one changed')]
realize = selected[selected.index('def realize ('):selected.index('def edit (')]
at = 'clean.map fun (i,raw) => (v.strtab.file.pos+i,raw)'
assert realize.count(at) == 1
prior += ('open Std.Rco.HasRcoIntersection (intersection)\n'
          + 'private theorem at_eq (v : Image) (ws : Writes) : ws.map (fun (i,raw) => (v.strtab.file.pos+i,raw)) = v.atPool ws := rfl\n'
          + retire.replace('private def retire (','private def oldRetire (',1)
          + 'private theorem prior_retire (v src spans refs req) : oldRetire v src spans refs req = retire v src spans refs req false := by rfl\n'
          + realize.replace('def realize (','def legacyRealize (',1).replace(at,'v.atPool clean'))
qualification = (Path(__file__).parent.parent/'Qualification.lean').read_text().removeprefix('import Editor.Dynamic\n')
lib = editor/'.lake/build/lib/lean'
batteries = editor/'proofs/.lake/packages/batteries/.lake/build/lib/lean'
with TemporaryDirectory(prefix='patchelf-paired-meaning-') as temp:
    base = Path(temp)
    mod = base/'Editor'
    mod.mkdir()
    for dep in (lib/'Editor').glob('*.olean*'):
        if not dep.name.startswith('Dynamic.'):
            (mod/dep.name).symlink_to(dep)
    (mod/'Dynamic.lean').write_bytes(current+b'\nnamespace Editor.Dynamic\nopen Header (Writes emit Area)\n'+prior.encode()+b'\nend Editor.Dynamic\n'+qualification.encode())
    (base/'Meaning.lean').write_bytes(Path(__file__).with_name('Meaning.lean').read_bytes())
    env = dict(os.environ,LEAN_PATH=str(lib))
    subprocess.run(['lean','-DwarningAsError=true','-o','Editor/Dynamic.olean','Editor/Dynamic.lean'],cwd=base,env=env,check=True)
    env['LEAN_PATH'] = os.pathsep.join(map(str,(base,batteries,lib)))
    subprocess.run(['lean','-DwarningAsError=true','-o','Meaning.olean','Meaning.lean'],cwd=base,env=env,check=True)
    subprocess.run(['leanchecker','--fresh','Meaning'],cwd=base,env=env,check=True)
