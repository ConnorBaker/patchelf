import Patchelf.Elf.MipsRuntime
namespace Patchelf.Elf.ClassView.CompactProof

private theorem loop_congr {m : Type → Type} [Monad m] {α β : Type} (xs : List α) (x : β)
    (f g : α → β → m (ForInStep β)) (step : ∀ a ∈ xs, ∀ b, f a b = g a b) :
    forIn xs x f = forIn xs x g := by
  induction xs generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons]
    rw [step a (by simp)]
    congr 1
    funext r
    cases r with
    | done => rfl
    | yield b => exact ih b (fun z hz => step z (by simp [hz]))

private theorem range_congr {m : Type → Type} [Monad m] {β : Type} (n : Nat) (x : β)
    (f g : Nat → β → m (ForInStep β)) (step : ∀ i < n, ∀ b, f i b = g i b) :
    forIn [:n] x f = forIn [:n] x g := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop_congr _ _ _ _ (fun i hi => step i (by simpa [Std.Legacy.Range.size] using hi))

private theorem locate_shift (schema : Schema) (slot : Slot) (p q : Nat) :
    schema.locate slot (p+q) =
      ⟨p+(schema.locate slot q).pos,(schema.locate slot q).len⟩ := by
  induction schema generalizing q with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨label,width⟩
    simp only [Schema.locate]
    split
    · rfl
    · rw [Nat.add_assoc,ih]

private theorem locate_limit (schema : Schema) (slot : Slot) (q : Nat) :
    (schema.locate slot q).pos + (schema.locate slot q).len ≤ q + schema.size := by
  induction schema generalizing q with
  | nil => simp [Schema.locate,Schema.size]
  | cons head tail ih =>
    rcases head with ⟨label,width⟩
    by_cases h : (label == slot) = true
    · simp [Schema.locate,h,Schema.size]
    · simpa [Schema.locate,h,Schema.size,Nat.add_assoc] using ih (q+width)

private theorem read_local (f : Format) (dst : ByteArray) (pos len off width : Nat)
    (bound : off + width ≤ (dst.extract pos (pos+len)).size) :
    f.read dst (pos+off) width = f.read (dst.extract pos (pos+len)) off width := by
  let step (b : ByteArray) (base i acc : Nat) : Id (ForInStep Nat) :=
    pure (.yield (acc*256+(b[base+f.digit width (width-1-i)]?.getD 0).toNat))
  change forIn (m:=Id) [:width] 0 (step dst (pos+off)) =
    forIn (m:=Id) [:width] 0 (step (dst.extract pos (pos+len)) off)
  apply range_congr
  intro i hi acc
  have j : f.digit width (width-1-i) < width := by unfold Format.digit; split <;> omega
  have inRow : off + f.digit width (width-1-i) < (dst.extract pos (pos+len)).size := by
    omega
  have inDst := ByteArray.getElem_extract_aux inRow
  dsimp only [step]
  simp only [Nat.add_assoc, getElem?_pos (dst.extract pos (pos+len)) (off + f.digit width (width-1-i)) inRow, getElem?_pos dst (pos + (off + f.digit width (width-1-i))) inDst,ByteArray.getElem_extract]

theorem field_local (f : Format) (dst bs : ByteArray) (schema : Schema) (pos : Nat)
    (slot : Slot) (row : (⟨pos,schema.size⟩ : Span).bytes dst = bs)
    (size : bs.size = schema.size) :
    f.field dst schema pos slot = f.field bs schema 0 slot := by
  subst bs
  unfold Span.bytes at *
  let s := schema.locate slot 0
  have bound : s.pos+s.len ≤ schema.size := by simpa [s] using locate_limit schema slot 0
  have atPos : schema.locate slot pos = ⟨pos+s.pos,s.len⟩ := by simpa [s] using locate_shift schema slot pos 0
  unfold Format.field
  rw [atPos]
  change f.read dst (pos+s.pos) s.len = f.read (dst.extract pos (pos+schema.size)) s.pos s.len
  apply read_local
  rw [show (dst.extract pos (pos+schema.size)).size = schema.size from size]
  exact bound

end Patchelf.Elf.ClassView.CompactProof
