import Editor.Dynamic

open Editor.Dynamic

/-- Replacing occupied rows cannot realize the released first-insertion row-list laws. -/
theorem reusedRow_debug {old fresh : List WordRow} (same : fresh.length = old.length)
    (absent : old.any (fun r => r.1 == 21) = false) : fresh ≠ debugWords old := by
  rintro rfl
  simp [debugWords, absent] at same

theorem reusedRow_flags {old fresh : List WordRow} (same : fresh.length = old.length)
    (absent : old.findIdx? (·.1 == flags1) = none) : fresh ≠ flagWords old := by
  rintro rfl
  simp [flagWords, absent] at same
