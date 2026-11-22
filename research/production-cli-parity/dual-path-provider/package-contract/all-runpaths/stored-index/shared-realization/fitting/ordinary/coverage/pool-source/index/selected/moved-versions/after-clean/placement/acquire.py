"""Extract the exact acquisition and arithmetic search from the frozen product."""
from pathlib import Path
import subprocess
import sys

repo, destination=sys.argv[1:]
s=subprocess.check_output(['git','-C',repo,'show','70ce8a2c53:lean/Patchelf/Elf/MappedPathSet.lean'],text=True)
lo=s.index('  let first :=',s.index('def versionPoolAddress ('))
mid=s.index('  for k in [:(last-first)/alignment+1]',lo)
end=s.index('\n/-- Source-zero gap realization',mid)
Path(destination).write_text('''import Patchelf.CLI.Flags
namespace OriginalPlacement
open Patchelf.Elf ClassView MappedPathSet
abbrev Reads := Array (Nat × UInt8)
def acquire (src : ByteArray) (s : PathNameSource) (cut endVA alignment : Nat) (payload : ByteArray) :
    Except String (Nat × Nat × Reads) := do
'''+s[lo:mid]+'''  return (first,last,reads)

def choose (first last alignment : Nat) (payload : ByteArray) (reads : Reads) : Except String Nat := do
'''+s[mid:end]+'''
theorem split (src : ByteArray) (s : PathNameSource) (cut endVA alignment : Nat) (payload : ByteArray) :
    versionPoolAddress src s cut endVA alignment payload =
      (do let (first,last,reads) ← acquire src s cut endVA alignment payload
          choose first last alignment payload reads) := by
  simp only [versionPoolAddress, acquire, choose, bind_assoc, pure_bind]
  rfl

#print axioms split
end OriginalPlacement
''')
