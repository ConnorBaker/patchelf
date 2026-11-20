import Types
open Patchelf.Elf ClassView

theorem unsupported_type_skipped (f : Format) (names : Array (Option ByteArray))
    (slots : PathVersionNeeds.SlotMap) (i : Nat) (data : ByteArray)
    (version : Unit → Except String ByteArray)
    (high : (f.field data f.symbol 0 .info) % 16 > 2) :
    PathVersionNeeds.imported f names slots i data version = .ok none := by
  simp [PathVersionNeeds.imported,high]; rfl
#print axioms unsupported_type_skipped
