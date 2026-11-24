"""Check the old rule interpreter on the same state and effect as the final candidate."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
spec = runpy.run_path(str(here.parent / 'interpretation/materialize.py'))
old, candidate = [spec['pinned'](Path(p), key) for p,key in zip(
    sys.argv[1:], (spec['BASE'], spec['CANDIDATE']), strict=True)]
fragment = (here/'Flow.lean.in').read_text()
legacy_rules = spec['adapted_parser'](old)
module = ('import Batteries.Lean.LawfulMonad\n' + candidate + '\n' + legacy_rules +
          '\n' + fragment + '\n#print axioms flow\n')
with tempfile.TemporaryDirectory(prefix='patchelf-argv-equations-') as scratch:
    root = Path(scratch)
    (root/'Main.lean').write_text(module)
    checked = subprocess.run([os.environ.get('LEAN', 'lean'), '-DwarningAsError=true',
                              '-o', 'Main.olean', 'Main.lean'],
                             cwd=root, check=True, text=True, capture_output=True)
expected = '[propext, Classical.choice, Quot.sound]'
assert not checked.stderr and len(checked.stdout.splitlines()) == 1
assert ".flow' depends on axioms: " + expected in checked.stdout
digest = lambda s: hashlib.sha256(s.encode()).hexdigest()
print(json.dumps(dict(lean_version=subprocess.check_output(
    [os.environ.get('LEAN', 'lean'), '--version'], text=True).strip(), old=spec['BASE'],
    candidate=spec['CANDIDATE'], adapted_parser_lines=len(legacy_rules.splitlines()),
    proof_lines=len(fragment.splitlines()), proof_sha256=digest(fragment), module_sha256=digest(module),
    axioms=checked.stdout.strip()), indent=2))
