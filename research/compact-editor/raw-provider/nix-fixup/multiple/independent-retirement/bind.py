"""Emit the archived public file constructor in the comparison namespace."""
from pathlib import Path
import subprocess
import sys

repo = next(p for p in Path(__file__).resolve().parents if (p / 'editor/lean-toolchain').is_file())
revision = '1707d35e2c99a62d6bb8ca019fb0d80d106abc74'

def source(path):
    return subprocess.check_output(['git', '-C', repo, 'show', revision + ':editor/' + path], text=True)

directory = source('Editor/SearchPath.lean').split('def shrink ', 1)[1].split('\n\n', 1)[0]
entry = source('proofs/NixFixup.lean').split('def fromOriginal ', 1)[1].split('\nend NixFixup', 1)[0]
assert entry.count('Fit.qualifiedAction rev src target') == 1
assert entry.count('SearchPath.shrink (m := Id)') == 1
entry = entry.replace('Fit.qualifiedAction rev src target', 'Fit.Before.qualifiedAction rev src target')
entry = entry.replace('SearchPath.shrink (m := Id)', 'SearchPath.at1707 (m := Id)')
s = ('import NixAdmission\nopen Editor\nnamespace Editor.SearchPath\ndef at1707 ' + directory +
     '\nend Editor.SearchPath\nnamespace NixFixup\ndef at1707 ' + entry + '''
theorem archived_eq (src : ByteArray) (oracle : ByteArray → Bool) :
    at1707 src oracle = priorResult src oracle := rfl
theorem archived_publication (src : ByteArray) (oracle : ByteArray → Bool) :
    ∀ x, at1707 src oracle = .ok x → fromOriginal src oracle = .ok x :=
  allPrevious src oracle
end NixFixup
#print axioms NixFixup.archived_publication
''')
Path(sys.argv[1]).write_text(s)
