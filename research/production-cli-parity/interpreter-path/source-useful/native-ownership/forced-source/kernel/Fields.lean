import ReadWindow
namespace Patchelf.Elf.ClassView
theorem locate_shift (s : Schema) (slot : Slot) (base off : Nat) :
    s.locate slot (base+off) =
      ⟨base+(s.locate slot off).pos, (s.locate slot off).len⟩ := by
  induction s generalizing off with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨label,width⟩
    simp only [Schema.locate]
    split
    · rfl
    · rw [Nat.add_assoc, ih]

theorem locate_end (s : Schema) (slot : Slot) (off : Nat) :
    (s.locate slot off).pos + (s.locate slot off).len ≤ off + s.size := by
  induction s generalizing off with
  | nil => simp [Schema.locate,Schema.size]
  | cons h t ih =>
    rcases h with ⟨label,width⟩
    simp only [Schema.locate,Schema.size,List.map_cons,List.sum_cons]
    split
    · simp
    · simpa only [Nat.add_assoc,Schema.size] using ih (off+width)

theorem fieldExtract (f : Format) (b : ByteArray) (s : Schema) (base size off : Nat) (slot : Slot)
    (row : off + s.size ≤ size) :
    f.field b s (base+off) slot = f.field (b.extract base (base+size)) s off slot := by
  unfold Format.field
  rw [locate_shift, readExtract _ _ _ _ _ _ (Nat.le_trans (locate_end _ _ _) row)]

#print axioms fieldExtract
end Patchelf.Elf.ClassView
