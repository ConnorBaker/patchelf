module
@[expose] public section
namespace Patchelf.Elf.SectionDisplacement
/-- Displacement of an ordinary non-TLS defined symbol in an allocated owner.
Index/flags/TLS eligibility is checked by each actual format reader. -/
def inOwner (kind base size value : Nat) : Bool :=
  kind == 3 && value == base || base ≤ value && value < base+size

def offset (kind base size value : Nat) : Option Nat :=
  if inOwner kind base size value
  then some (value-base) else none

theorem offset_of_inside (h : base ≤ value) (bound : value < base+size) :
    offset kind base size value = some (value-base) := by
  simp [offset,inOwner,h,bound]
end Patchelf.Elf.SectionDisplacement
