import Patchelf.Elf.MappedPathSet

open Patchelf.Elf

/-- The counted spelling and its terminating byte determine the actual lookup
at that index even if other offsets contain the same spelling. -/
theorem selectedLookup (a b raw : ByteArray) (i : Nat)
    (original : a.extract i (i + raw.size + 1) = raw.push 0)
    (kept : b.extract i (i + raw.size + 1) = a.extract i (i + raw.size + 1)) :
    (StringTable.mk b).lookup i = (StringTable.mk a).lookup i := by
  rw [StringTable.lookup_of_stored_bytes b raw i (kept.trans original),
    StringTable.lookup_of_stored_bytes a raw i original]
#print axioms selectedLookup
