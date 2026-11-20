import ReadRowFields
open Patchelf.Elf Reader ClassView StoredNeeded
namespace Patchelf.Elf.ResolutionCache.Phases

def rankOf (n i : Nat) := if i < n then i else i-1

theorem rank_inside (hn : n < size) (hi : i < size) (other : i ≠ n) :
    rankOf n i < size-1 := by unfold rankOf; split <;> omega

theorem poolAtRank (old new : Array ClassView.Section) (n : Nat) (hn : n < old.size)
    (sz : new.size = old.size-1)
    (rows : ∀ i (hi : i < old.size) (other : i ≠ n), rowSummary (new[rankOf n i]'(sz ▸ rank_inside hn hi other)) =
      rowSummary old[i]) (k : Nat) (other : k ≠ n) :
    (new[rankOf n k]?).map rowSummary = (old[k]?).map rowSummary := by
  by_cases hi : k < old.size
  · have hj : rankOf n k < new.size := sz ▸ rank_inside hn hi other
    simp [Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hj,rows k hi other]
  · have hj : ¬ rankOf n k < new.size := by unfold rankOf; split <;> omega
    simp [Array.getElem?_eq_none (by omega : old.size ≤ k),Array.getElem?_eq_none (by omega : new.size ≤ rankOf n k)]

end Patchelf.Elf.ResolutionCache.Phases
