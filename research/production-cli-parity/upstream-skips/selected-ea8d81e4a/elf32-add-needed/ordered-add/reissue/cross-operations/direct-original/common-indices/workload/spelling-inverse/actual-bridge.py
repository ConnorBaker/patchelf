"""Materialize the old interpreter under a disjoint name for new-kernel rewrites."""
from pathlib import Path
import sys
proof,old=map(Path,sys.argv[1:])
header=proof.read_text().split('def projected (',1)[0]
source=old.read_text()
old_slots=source.split('def neededSlots (',1)[1].split('open ClassView in\ndef dependencySlots',1)[0]
print(header.replace('namespace Patchelf.CLI.InverseImage','namespace Patchelf.CLI.InverseCompatibility'))
print('def originalSlots ('+old_slots)
print('theorem current_eq_original : neededSlots src f pos rows old e = originalSlots src f pos rows old e := by')
print('  simp only [neededSlots,originalSlots,offers]')
print('end Patchelf.CLI.InverseCompatibility')
