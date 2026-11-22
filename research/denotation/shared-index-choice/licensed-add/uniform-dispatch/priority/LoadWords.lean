import Patchelf.Elf.BootstrapPrefix

open Patchelf Elf ClassView StoredNeeded BootstrapPrefix

namespace LoadWordsReview

/-- The previous writer starts its fold with earlier metadata. Keeping the five
    LOAD assignments separately leaves both its first error and its ordered bytes intact. -/
theorem loadWords_append (f : Format) (size base : Nat) (row : Slot → Nat)
    (start va delta : Nat) (tail : Words) :
    ([(Slot.offset), .address, .physicalAddress, .fileSize, .memorySize].map
      (fun k => (k, prefixField row start va delta k))).foldlM
        (fun ws kv => assignScalar f size f.program base kv.1 kv.2 ws) tail =
      (loadWords f size base row start va delta).map (· ++ tail) := by
  simp only [loadWords, List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil, assignScalar]
  repeat' first | rfl | split

end LoadWordsReview
