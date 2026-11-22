from pathlib import Path
import sys
d=Path(sys.argv[1]);old=(d/'start/Patchelf/Elf/BootstrapPrefix.lean').read_text()
s=old[old.index('def prepare ('):old.index('def Assignment.finish')].strip()
assert s.count('decide (Licensed')==2
abstract=s.replace('def prepare (','def byCheck (check : ByteArray → Words → List Span → Bool) (',1).replace('decide (Licensed src candidate.words keep)','check src candidate.words keep').replace('decide (Licensed (padded src candidate.extra) candidate.words keep)','check (padded src candidate.extra) candidate.words keep')
(d/'Same.lean').write_text('import Exact\nopen Patchelf Patchelf.Elf ClassView StoredNeeded\nnamespace BootstrapPrefix\n'+abstract+'''

theorem samePrepare (src text : ByteArray) (keep : List Span) :
    prepare src text keep = byCheck (fun b ws rs => decide (Licensed b ws rs)) src text keep := by
  change byCheck licensedSpans src text keep = _
  have same : licensedSpans = fun b ws rs => decide (Licensed b ws rs) := by
    funext b ws rs
    exact FieldAssignments.licensedSpans_eq b ws rs
  rw [same]
end BootstrapPrefix
#print axioms BootstrapPrefix.samePrepare
''')
