import ElfTheory.Addition
open ElfTheory Addition

namespace RetagOrder

private theorem miss_on_opposite (o : Removal.Original src) (empty : NeededRead.values o.rows (pathSelection force).tag = []) :
    direct? src name force = none := by
  have miss : PathFitting.acquire? src o (pathSelection force).tag name = none := by
    cases force <;> simp_all [pathSelection,Selection.tag,PathFitting.acquire?,guard]
  simp [direct?,o.selected,miss]

/-- A cached retag has no original fitting slot in the requested mode. -/
theorem retag_misses (phase : pathAction? src name force = some .keepNote) : direct? src name force = none := by
  cases found : Removal.original? src with
  | none => simp [pathAction?,found] at phase
  | some o =>
    apply miss_on_opposite o
    by_cases active : NeededRead.values o.rows (pathSelection force).tag = []
    · exact active
    · cases other : NeededRead.values o.rows (pathSelection (!force)).tag with
      | nil =>
        simp [pathAction?, found, active, other, guard, Option.bind_eq_some_iff] at phase
        rcases phase with ⟨_,view,_,last⟩
        by_cases free : view = ⟨none,[]⟩
        · simp [free] at last
        · cases read : (pathSelection force).read o <;> simp [free,read] at last <;> cases last
      | cons a as =>
        simp [pathAction?, found, active, other, guard] at phase
        cases phase

end RetagOrder
