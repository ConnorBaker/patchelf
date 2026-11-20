import RetainedPoolRead
import Patchelf.Elf.StoredNeeded
namespace Patchelf.Elf.ClassView.CommonPool
open Patchelf.Research.ProductionInsertion

abbrev strings (src : ByteArray) (pos len : Nat) := StringTable.mk ((Span.mk pos len).bytes src)

theorem extend {src pos small large i text} (bound : small ≤ large)
    (seen : (strings src pos small).lookup i = some text) :
    (strings src pos large).lookup i = some text := by
  change (StringTable.mk (src.extract pos (pos+large))).lookup i = some text
  rw [ByteArray.extract_eq_extract_append_extract (pos+small) (by omega) (by omega)]
  exact retained_pool_read _ _ _ _ seen

theorem lookup_iff {src pos a b i text} :
    (strings src pos (min a b)).lookup i = some text ↔
      (strings src pos a).lookup i = some text ∧ (strings src pos b).lookup i = some text := by
  constructor
  · intro h
    exact ⟨extend (Nat.min_le_left _ _) h,extend (Nat.min_le_right _ _) h⟩
  · intro h
    rcases Nat.le_total a b with hab | hba
    · simpa only [Nat.min_eq_left hab] using h.1
    · simpa only [Nat.min_eq_right hba] using h.2

theorem common_iff_success {src pos a b i x y}
    (left : (strings src pos a).lookup i = some x)
    (right : (strings src pos b).lookup i = some y) :
    x = y ∧ (strings src pos (min a b)).lookup i = some x := by
  have eq : x = y := by
    rcases Nat.le_total a b with hab | hba
    · exact Option.some.inj ((extend hab left).symm.trans right)
    · exact Option.some.inj (left.symm.trans (extend hba right))
  exact ⟨eq, lookup_iff.mpr ⟨left,eq ▸ right⟩⟩
end Patchelf.Elf.ClassView.CommonPool
