import RegisteredPageBudget
import AlignedBacking
namespace ElfDenotation.PageRehome

/-- The aligned straddling placement exists exactly when the computed extension fits
the available backing, the table width and the finest elected protection boundary. -/
theorem aligned_budget :
    (∃ e, accepts [4096,16384,65536] start inside preceding width e ∧ e ≤ width ∧
        (start-e) % max 8 alignment = 0) ↔
      AlignedBacking.amount start width inside alignment ≤ min width (min preceding (start % 4096)) := by
  let least := AlignedBacking.amount start width inside alignment
  have lower : width-inside ≤ least :=
    (CongruentPlacement.bounds (width-inside) start (show 0 < max 8 alignment by omega)).1
  have pos : ∀ p ∈ ([4096,16384,65536] : List Nat), 0 < p := by simp
  constructor
  · rintro ⟨e,⟨room, available, enough, kept⟩,within,aligned⟩
    have h := AlignedBacking.placement (address := start) (size := width) (inside := inside)
      (alignment := alignment) (by omega)
    have minimal := h.2.2.2 e (by omega) room aligned
    have finest := (same_start_iff (page := 4096) (by decide) room).1 (kept 4096 (by simp))
    omega
  · intro budget
    change least ≤ _ at budget
    have room : least ≤ start := by have := Nat.mod_le start 4096; omega
    have enough := AlignedBacking.placement (address := start) (size := width) (inside := inside)
      (alignment := alignment) (lower.trans room)
    have one : ∃ e, accepts [4096,16384,65536] start 0 preceding least e := by
      apply registered_budget.mpr
      omega
    have works := (least_extension pos).mp one
    simp only [Nat.sub_zero] at works
    exact ⟨least, ⟨room, by omega, by omega, works.2.2.2⟩, by omega, enough.2.2.1⟩

end ElfDenotation.PageRehome
