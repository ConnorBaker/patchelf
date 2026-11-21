import Stored
namespace PackageRpath.Stored
open Patchelf.Elf StoredNeeded

theorem pick_below (s : Site) (w : ByteArray) (accept : Nat → Bool) {cur j B : Nat}
    (hc : cur < B) (hj : j < B) (hm : j ∈ s.codes)
    (hn : s.names j = some (w,w)) (ha : accept j) :
    ∃ k < B, pick s w cur accept = some k := by
  cases h : pick s w cur accept with
  | none =>
    have := (unavailable s w cur accept).1 h j (List.mem_cons_of_mem _ hm) hn
    simp [ha] at this
  | some k =>
    refine ⟨k, ?_, rfl⟩
    rcases List.find?_cons_eq_some.mp h with ⟨_,rfl⟩ | ⟨_,hr⟩
    · exact hc
    · by_cases hk : k < B
      · exact hk
      have := (List.find?_range_eq_some.mp hr).2.2 j (by omega)
      simp [Site.matchesWindows_eq, hn, ha] at this

end PackageRpath.Stored
