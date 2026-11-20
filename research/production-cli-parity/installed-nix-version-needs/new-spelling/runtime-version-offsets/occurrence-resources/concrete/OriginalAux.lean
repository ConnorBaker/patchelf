import Patchelf.Elf.StoredNeeded
open Patchelf.Elf ClassView StoredNeeded
namespace VersionNameUse

/-- Original scalar observable before offset information was retained. -/
def original (f : Format) (s : Site) (raw : ByteArray) (last : Bool) :
    Except String (Auxiliary × Nat) := do
  let some names := s.names (f.read raw 8 4) | throw "invalid version auxiliary string reference"
  let stride := f.read raw 12 4
  need (if last then stride == 0 else stride ≥ 16 && stride%4 == 0) "auxiliary count or link differs"
  return ((f.read raw 0 4,f.read raw 4 2,f.read raw 6 2,names),stride)

theorem original_eq (f s raw last) : auxiliary f s raw last = original f s raw last := by
  unfold auxiliary auxiliaryAt original
  cases names : s.names (f.read raw 8 4) <;> simp only [names]
  · rfl
  · cases need (if last then f.read raw 12 4 == 0 else
        decide (f.read raw 12 4 ≥ 16) && f.read raw 12 4 % 4 == 0)
          "auxiliary count or link differs" <;> rfl

end VersionNameUse
#print axioms VersionNameUse.original_eq
