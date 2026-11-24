"""Run with the pinned SDK on PATH: python3 check.py REPOSITORY CANDIDATE_EDITOR."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

repo, editor = (Path(a).resolve() for a in sys.argv[1:])
older = subprocess.check_output(['git', '-C', repo, 'show', 'a4d63af43:editor/Editor/Dynamic.lean'], text=True)
current = (editor / 'Editor/Dynamic.lean').read_bytes()
assert hashlib.sha256(current).hexdigest() == '542fa67ab581102d2d8011c2ab6378a382f74f2aa2aacf963ebc8812397c500c'
retire = older[older.index('private def retire ('):older.index('/-- Interpret one changed')]
realize = older[older.index('def realize ('):older.index('def edit (')]
legacy = ('namespace Editor.Dynamic\nopen Header (emit Writes Area Entry)\nopen Std.Rco.HasRcoIntersection (intersection)\n'
          + retire.replace('private def retire (', 'private def oldRetire (', 1)
          + 'private theorem prior_retire (v src spans refs req) : oldRetire v src spans refs req = retire v src spans refs req false := by rfl\n'
          + realize.replace('def realize (', 'def legacyRealize (', 1) + 'end Editor.Dynamic\n')
law = Path(__file__).with_name('Qualification.lean').read_text().removeprefix('import Editor.Dynamic\n')
lib = editor / '.lake/build/lib/lean'
with tempfile.TemporaryDirectory(prefix='patchelf-edit-qualification.') as tmp:
    root = Path(tmp)
    dest = root / 'Editor'
    dest.mkdir()
    for dep in (lib/'Editor').glob('*.olean*'):
        if not dep.name.startswith('Dynamic.'):
            (dest/dep.name).symlink_to(dep)
    (dest/'Dynamic.lean').write_bytes(current + b'\n' + legacy.encode() + law.encode())
    env = dict(os.environ, LEAN_PATH=str(lib))
    subprocess.run(['lean', '-DwarningAsError=true', '-o', 'Editor/Dynamic.olean', 'Editor/Dynamic.lean'], cwd=root, env=env, check=True)
    env['LEAN_PATH'] = str(root) + os.pathsep + str(lib)
    subprocess.run(['leanchecker', '--fresh', 'Editor.Dynamic'], cwd=root, env=env, check=True)
