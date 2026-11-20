import NeededStructure

namespace Patchelf.Research.UsefulStoredNeeded
open Elf ClassView NeededFootprint StoredNeeded

/-- Raw hash, flags, other (including the hidden bit), runtime and section-linked names. -/
abbrev Auxiliary := Nat × Nat × Nat × Names
abbrev VersionRequirements := List (Nat × List Auxiliary)

private def chain (f : Format) (extent : Span) (s : Site) (pos : Nat) :
    Nat → Q (List Auxiliary)
  | 0 => pure []
  | n+1 => do
    guardQ (extent.pos ≤ pos && pos+16 ≤ extent.pos+extent.len) "version auxiliary outside elected extent"
    let raw ← fetch ⟨pos,16⟩
    let some names := s.names (f.read raw 8 4) | fail "invalid version auxiliary string reference"
    let stride := f.read raw 12 4
    guardQ (if n == 0 then stride == 0 else stride ≥ 16 && stride%4 == 0) "auxiliary count or link differs"
    return (f.read raw 0 4,f.read raw 4 2,f.read raw 6 2,names) :: (← chain f extent s (pos+stride) n)

private def requirement (f : Format) (extent : Span) (s : Site) : Q (Nat × List Auxiliary) := do
  let base := s.word.pos-4
  let first ← fetch ⟨base,4⟩
  let rev := f.read first 0 2
  let count := f.read first 2 2
  let off ← scalar f ⟨base+8,4⟩
  guardQ (rev == 1 && count > 0 && count ≤ extent.len/16 && off > 0 && off%4 == 0)
    "invalid version auxiliary descriptor"
  return (rev,← chain f extent s (base+off) count)

def requirements (size : Nat) : Q ((Format × List Site) × VersionRequirements) := do
  let ((f,ss),extent) ← select size
  let some body := extent | return ((f,ss),[])
  return ((f,ss),← (ss.filter (·.version)).mapM (requirement f body))

end Patchelf.Research.UsefulStoredNeeded
