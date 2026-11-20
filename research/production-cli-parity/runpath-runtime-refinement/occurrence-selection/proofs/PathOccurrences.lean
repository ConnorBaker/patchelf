import Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView
abbrev StringRefs := Array (Nat × ByteArray)

/-- Replace the decoded payload of exactly the requested roles, preserving order and mode. -/
def substituteRefs (role : Nat → Bool) (text : ByteArray) (xs : StringRefs) : StringRefs :=
  xs.map fun (k,s) => (k,if role k then text else s)

theorem substituteRefs_overwrite (role : Nat → Bool) (s t : ByteArray) (xs : StringRefs) :
    substituteRefs role t (substituteRefs role s xs) = substituteRefs role t xs := by
  simp only [substituteRefs,Array.map_map]
  congr 1
  funext ⟨k, bytes⟩
  by_cases h : role k = true <;> simp [Function.comp_apply,h]

theorem same_requested_iff (role : Nat → Bool) (s t : ByteArray) (left right : StringRefs) :
    substituteRefs role s left = substituteRefs role s right ↔
      substituteRefs role t left = substituteRefs role t right := by
  constructor <;> intro h
  · simpa [substituteRefs_overwrite] using congrArg (substituteRefs role t) h
  · simpa [substituteRefs_overwrite] using congrArg (substituteRefs role s) h

end Patchelf.Elf.ClassView
