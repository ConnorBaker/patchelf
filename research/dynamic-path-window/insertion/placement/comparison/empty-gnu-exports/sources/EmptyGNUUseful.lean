import GNURoleQuery
namespace ElfDenotation.GNURoleQuery
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles SelectedHash

/-- Original-source empty export buckets imply successful named observation.
The legacy completeness error stays explicit; arbitrary imports are permitted. -/
theorem empty_useful (present : obs.gnu = some payload)
    (invalid : ¬ SymbolHash.SourceGNUValid (gnuTable obs.symbols.length payload) (names obs.symbols))
    (clear : emptyBuckets (gnuTable obs.symbols.length payload) = true) :
    ∃ out, observe obs selectedRoles = .ok out ∧ out.val.empty = true := by
  refine ⟨⟨_,actual_empty selectedRoles present invalid clear⟩,?_,rfl⟩
  unfold observe
  split
  · rename_i absent
    rw [present] at absent
    cases absent
  · rename_i p hp
    have eq : p = payload := Option.some.inj (hp.symm.trans present)
    cases eq
    simp only [invalid,clear,↓reduceDIte]

/-- Prior canonical validation retains the successful legacy query guarantee. -/
theorem complete_useful (present : obs.gnu = some payload)
    (valid : SymbolHash.SourceGNUValid (gnuTable obs.symbols.length payload) (names obs.symbols)) :
    ∃ out, observe obs selectedRoles = .ok out ∧ out.val.empty = false := by
  refine ⟨⟨_,actual_query selectedRoles present valid⟩,?_,rfl⟩
  unfold observe
  split
  · rename_i absent
    rw [present] at absent
    cases absent
  · rename_i p hp
    have eq : p = payload := Option.some.inj (hp.symm.trans present)
    cases eq
    simp only [valid,↓reduceDIte]
end ElfDenotation.GNURoleQuery
