import ElfTheory.Spelling

namespace SpellingBatch
open ElfTheory

/-- Check one bounded spelling against the proposed value of its source coordinates. -/
def allows (size i : Nat) (name : ByteArray) (value : Nat → UInt8) : Bool :=
  (Spelling.requirements 0 size i name).any fun q => q.all fun (p,b) => p.read value == b

theorem reads (ok : allows size i name value) :
    Indirect.spelling (Spelling.pool 0 size value) i = some name := by
  apply (Spelling.at_iff ..).mpr
  simpa [allows, Option.any_eq_true, Coordinates.Satisfies, List.all_eq_true] using ok

end SpellingBatch
