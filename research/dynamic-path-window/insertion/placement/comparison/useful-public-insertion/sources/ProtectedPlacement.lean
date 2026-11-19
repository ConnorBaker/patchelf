import AlignedPageBudget
import RoundedCoverage

namespace ElfDenotation.PageRehome
open RoundedCoverage

/-- The nominal and three registered page guards after backward extension.
The nominal upper endpoint is unchanged when the extension fits before start. -/
def tableCovered (start size width extension : Nat) : Prop :=
  let address := start - extension
  let stop := address + (size + extension)
  (address ≤ address ∧ address + width ≤ stop) ∧
    covered 4096 address stop address width ∧ covered 16384 address stop address width ∧
    covered 65536 address stop address width

private theorem protected_iff (room : e ≤ start) :
    tableCovered start size width e ↔ start - e + width ≤ (start + size) / 65536 * 65536 := by
  unfold tableCovered
  rw [registered_coverage]
  have same : start - e + (size + e) = start + size := by omega
  simp [same]

/-- The observer returns each rounded start and stop. This is equality of those
coordinates for every registered page, independently of the PHT result. -/
theorem same_protection_coordinates (room : e ≤ start) :
    (∀ p ∈ [4096,16384,65536], (GlibcPHTObserver.down p (start-e),
      GlibcPHTObserver.down p (start-e+(size+e))) =
      (GlibcPHTObserver.down p start,GlibcPHTObserver.down p (start+size))) ↔ e ≤ start%4096 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · intro same
    exact (same_start_iff (by decide) room).mp (same 4096 (Or.inl rfl)).1
  · intro bound p member
    refine ⟨?_,same_stop room⟩
    rcases member with rfl | rfl | rfl <;> apply (same_start_iff (by decide) room).mpr <;> omega

/-- Exact resource criterion for an aligned table straddling the prior RELRO start.
Old and new page starts agree. The new table fits nominal and rounded protection. -/
theorem protected_budget :
    (∃ e, accepts [4096,16384,65536] start inside preceding width e ∧ e ≤ width ∧
        (start-e) % max 8 alignment = 0 ∧ tableCovered start size width e) ↔
      let stop := (start+size)/65536*65536
      start ≤ stop ∧ AlignedBacking.amount start width (min inside (stop-start)) alignment ≤
        min width (min preceding (start % 4096)) := by
  dsimp only
  rw [← aligned_budget]
  constructor
  · rintro ⟨e, ⟨room,space,enough,kept⟩,within,aligned,covered⟩
    have hi := (protected_iff room).mp covered
    exact ⟨by omega,e,⟨room,space,by omega,kept⟩,within,aligned⟩
  · rintro ⟨startFits,e,⟨room,space,enough,kept⟩,within,aligned⟩
    exact ⟨e,⟨room,space,by omega,kept⟩,within,aligned,(protected_iff room).mpr (by omega)⟩

/-- Algebraic distinguishing case. No ELF source or old DYNAMIC admission is asserted. -/
example : AlignedBacking.amount 65520 32 32 8 = 0 ∧
    ¬ tableCovered 65520 64 32 0 ∧ tableCovered 65520 64 32 16 ∧
    AlignedBacking.amount 65520 32 (min 32 (65536-65520)) 8 = 16 := by
  unfold tableCovered covered AlignedBacking.amount CongruentPlacement.nextCongruent
  decide

end ElfDenotation.PageRehome
