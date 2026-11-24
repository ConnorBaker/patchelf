"""Materialize the selected program and the actual prior pure-rename entry in one Lean module."""
from pathlib import Path
import subprocess
import sys

repo, selected, dst = map(Path, sys.argv[1:])
prior = subprocess.check_output(['git','-C',repo,'show','893699da6:editor/Main.lean'], text=True)
start = '@[simp] private def afterInterpreterPrint '
func = prior[prior.index(start):prior.index('@[simp] private def withHeader')]
old = func.replace(start, 'private def old ', 1)
proof = Path(__file__).with_name('RenameFile.lean').read_text()
cmd = proof[proof.index('def cmd '):proof.index('theorem fileFixed')]
dst.write_text(selected.read_text() + '\n' + old + cmd + '''
theorem plainRename (src : ByteArray) (file : String) (m : SymbolRename.NameMap) :
    old src (cmd file m false) = afterInterpreterPrint src (cmd file m false) := by
  simp [old,afterInterpreterPrint,cmd,ByteArray.isEmpty]
''')
