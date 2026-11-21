import TableMode
namespace Patchelf.Elf.ClassView.ModeSource
/-- On either actual request mode, the previous second decode and comparison
accepts exactly when all path names of the successful original read match. -/
theorem admission_iff (pool text : ByteArray) (rows : Array (Nat × Nat))
    (mode : tag=15 ∨ tag=29) (original : refStrings pool rows = .ok refs) :
    refStrings pool (rows.map (tagOnly tag)) = .ok (retagText tag text refs) ↔
      ∀ r∈refs, pathTag r.1=true → r.2=text := by
  rw [tag_refs _ _ mode,original]
  change Except.ok (ε := String) (refs.map (tagOnly tag)) = _ ↔ _
  rw [Except.ok.injEq]
  unfold retagText
  rw [Array.map_inj_left]
  constructor
  · intro h r member active
    rcases r with ⟨t,b⟩
    simpa [tagOnly,active] using h (t,b) member
  · intro h r member
    rcases r with ⟨t,b⟩
    by_cases yes : pathTag t = true
    · simpa [tagOnly,yes] using h (t,b) member yes
    · simp [tagOnly,yes]
end Patchelf.Elf.ClassView.ModeSource
