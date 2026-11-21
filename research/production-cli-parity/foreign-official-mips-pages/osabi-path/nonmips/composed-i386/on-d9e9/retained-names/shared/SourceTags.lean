import Patchelf.CLI.Flags
open Patchelf.Elf.ClassView

namespace SourceTags
private theorem withinRows {f g : α → Except String (Option β)} (rows : Array α)
    (eq : ∀ r ∈ rows, f r = g r) : rows.filterMapM f = rows.filterMapM g := by
  cases rows with
  | mk xs =>
    simp only [List.filterMapM_toArray] 
    suffices xs.filterMapM f = xs.filterMapM g by rw [this]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filterMapM_cons,List.filterMapM_cons,eq x (by simp),ih (fun r hr => eq r (by simpa using Or.inr hr))]

/-- Without an extra elected tag, all successes and failures agree for the published pool. -/
theorem unchanged (pool : ByteArray) (rows : Array (Nat × Nat))
    (same : ∀ r ∈ rows, pathStringTag r.1 = stringRefTag r.1) :
    refStrings pool rows pathStringTag = refStrings pool rows := by
  apply withinRows
  intro r member
  rw [same r member]

end SourceTags
