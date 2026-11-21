import Legacy
open Patchelf Elf ClassView StoredNeeded PoolAppend LegacyOwners
namespace OwnerAblation
private abbrev Commutes (p : Except String α) (q : Except String β) (g : α → β) := q = g <$> p
private theorem next {p : Except String α} {q : Except String β} {g : α → β}
    (h : Commutes p q g) {f : α → Except String γ} {f' : β → Except String δ}
    {k : γ → δ} (step : ∀ x, Commutes (f x) (f' (g x)) k) :
    Commutes (p >>= f) (q >>= f') k := by
  subst q; cases p <;> simp_all [Commutes]
private theorem same (p : Except String α) : Commutes p p id := by cases p <;> rfl
private theorem list (xs : List ι) (f : ι → α → Except String (ForInStep α))
    (g : ι → β → Except String (ForInStep β)) (π : α → β)
    (each : ∀ i, ∀ a, Commutes (f i a) (g i (π a)) (projectStep π))
    (a : α) : Commutes (forIn xs a f) (forIn xs (π a) g) π := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.forIn_cons]
    apply next (each i a)
    intro step;cases step with
    | done b => rfl
    | yield b => exact ih b
private theorem range (n : Nat) (f : Nat → α → Except String (ForInStep α))
    (g : Nat → β → Except String (ForInStep β)) (π : α → β)
    (each : ∀ i a, Commutes (f i a) (g i (π a)) (projectStep π))
    (a : α) : Commutes (forIn [:n] a f) (forIn [:n] (π a) g) π := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  exact list _ _ _ _ each _
private theorem words (v : View) (src : ByteArray) (moves : Array Move)
    (p : PutField α) (q : PutField β) (π : α → β) (a : α)
    (scalar : ∀ a s b k n, Commutes (p a s b k n) (q (π a) s b k n) π) :
    Commutes (foldOwners v src a moves p) (foldOwners v src (π a) moves q) π := by
  unfold foldOwners
  apply next (g:=π)
  · rw [←Array.forIn_toList,←Array.forIn_toList]
    apply list
    intro s a
    dsimp only
    split
    · apply next (same _); intro _
      apply next (g:=π)
      · apply range
        intro i a
        dsimp only
        split
        · apply next (same _);intro _
          apply next (scalar ..);intro _;rfl
        · rfl
      · intro _;rfl
    · rfl
  · intro _;rfl
private theorem invalid (f : Format) (b : ByteArray) (s : Schema) (pos : Nat) (k : Slot) (n : Nat)
    (h : ¬Patchelf.Research.ClassWrites.Fits s pos b.size k n) :
    f.put b s pos k n=.error s!"value or location out of range for {repr k}" := by
  simp only [Patchelf.Research.ClassWrites.Fits] at h
  unfold Format.put
  simp [Span.within,and_assoc,h];rfl
theorem same_qualification (v : View) (src : ByteArray) (moves : Array Move) :
    ownerWords v src src.size moves=selections v src moves := rfl
theorem exact_owner (v : View) (src prior : ByteArray) (moves : Array Move) :
    Historical.transportOwners v src prior moves = ClassView.transportOwners v src prior moves := by
  have scalar : ∀ acc s b k n, Commutes (elect v.format prior.size acc s b k n)
      (v.format.put (emit prior acc) s b k n) (emit prior) := by
    intro a s b k n
    unfold elect
    split
    · rename_i h
      have p := field_assignment v.format (emit prior a) s b k n (by simpa only [emit_size] using h)
      simpa [Commutes, assignment,emit,oneCopy] using p
    · rename_i h
      exact invalid _ _ _ _ _ _ (by simpa only [emit_size] using h)
  exact words v src moves (elect v.format prior.size) v.format.put (emit prior) [] scalar
end OwnerAblation
#print axioms OwnerAblation.exact_owner
