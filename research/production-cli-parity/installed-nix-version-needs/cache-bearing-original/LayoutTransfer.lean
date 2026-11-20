import LayoutPhases
namespace Patchelf.Elf.ResolutionCache.Phases
open Reader Writer Encoder

private def mapped (f : α → β) : ForInStep α → ForInStep β
  | .done a => .done (f a)
  | .yield a => .yield (f a)

private theorem forIn_mapState (xs : List γ) (f : α → β) (a : α)
    (p : γ → α → Except String (ForInStep α)) (q : γ → β → Except String (ForInStep β))
    (step : ∀ x w, q x (f w) = (p x w).map (mapped f)) :
    forIn xs (f a) q = (forIn xs a p).map f := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons]
    rw [step]
    cases hp : p x a with
    | error _ => rfl
    | ok s => cases s with
      | done _ => rfl
      | yield a => exact ih a

private theorem forIn_then (xs : List γ) (f : α → β) (a : α)
    (p : γ → α → Except String (ForInStep α)) (q : γ → β → Except String (ForInStep β))
    (k : β → Except String δ) (l : α → Except String δ)
    (step : ∀ x w, q x (f w) = (p x w).map (mapped f))
    (next : ∀ w, k (f w) = l w) :
    (forIn xs (f a) q >>= k) = (forIn xs a p >>= l) := by
  rw [forIn_mapState xs f a p q step]
  cases forIn xs a p with
  | error _ => rfl
  | ok a => exact next a

private theorem forIn_then_map (xs : List γ) (f : α → β) (a : α)
    (p : γ → α → Except String (ForInStep α)) (q : γ → β → Except String (ForInStep β))
    (l : α → Except String δ) (k : β → Except String ε) (g : δ → ε)
    (step : ∀ x w, q x (f w) = (p x w).map (mapped f))
    (next : ∀ w, k (f w) = (l w).map g) :
    (forIn xs (f a) q >>= k) = (forIn xs a p >>= l).map g := by
  rw [forIn_mapState xs f a p q step]
  cases forIn xs a p with
  | error _ => rfl
  | ok a => exact next a

private theorem program_transfer (f : α → β) (p : α → Nat → ByteArray → α)
    (q : β → Nat → ByteArray → β) (put : ∀ a off bs, q (f a) off bs = f (p a off bs))
    (a : α) (phoff : Nat) (phdrs : Array ByteArray) :
    programRows q phoff phdrs (f a) = (programRows p phoff phdrs a).map f := by
  simp only [programRows,Std.Legacy.Range.forIn_eq_forIn_range',pure_bind,bind_pure]
  apply forIn_mapState
  intro x w
  dsimp only
  split <;> simp [pure,Except.pure,mapped,Except.map,put]

private theorem section_transfer (f : α → β) (p : α → Nat → ByteArray → α)
    (q : β → Nat → ByteArray → β) (put : ∀ a off bs, q (f a) off bs = f (p a off bs))
    (a : α) (e : ElfFile) (input : ByteArray) (note sh : Nat) :
    sectionRows q e input note sh (f a) =
      (sectionRows p e input note sh a).map (fun (x, b) => (f x,b)) := by
  unfold sectionRows
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',pure_bind]
  apply forIn_then_map _ (fun w : MProd Bool α => MProd.mk w.fst (f w.snd)) (MProd.mk true a)
  · intro x w; dsimp only; split
    · rfl
    · cases compactRow e input (input.extract (sh+x*64) (sh+(x+1)*64)) note (sh+(if x<note then x else x-1)*64) <;>
        simp [pure,Except.pure,bind,Except.bind,Except.map,mapped,put]
  · intro w; rfl

private theorem symbol_transfer (f : α → β) (p : α → Nat → ByteArray → α)
    (q : β → Nat → ByteArray → β) (put : ∀ a off bs, q (f a) off bs = f (p a off bs))
    (b : α → Nat → UInt8) (c : β → Nat → UInt8) (byte : ∀ a off, c (f a) off = b a off)
    (v : α → Nat → UInt16) (w : β → Nat → UInt16) (val : ∀ a off, w (f a) off = v a off)
    (a : α) (e : ElfFile) (note : Nat) :
    symbolRows q c w e note (f a) = (symbolRows p b v e note a).map f := by
  simp only [symbolRows,← Array.forIn_toList, Std.Legacy.Range.forIn_eq_forIn_range',pure_bind,bind_pure]
  apply forIn_mapState
  intro sym x
  dsimp only
  split
  · rfl
  · try simp only [pure_bind]
    split
    · rfl
    · try simp only [pure_bind]
      apply forIn_then_map _ f x
      · intro i z
        dsimp only
        simp only [val,put,byte]
        repeat' split
        all_goals simp [pure,Except.pure,mapped,Except.map]
      · intro z; rfl

theorem layout_transfer (f : α → β) (p : α → Nat → ByteArray → α)
    (q : β → Nat → ByteArray → β) (put : ∀ a off bs, q (f a) off bs = f (p a off bs))
    (b : α → Nat → UInt8) (c : β → Nat → UInt8) (byte : ∀ a off, c (f a) off = b a off)
    (v : α → Nat → UInt16) (w : β → Nat → UInt16) (val : ∀ a off, w (f a) off = v a off)
    (a : α) (s : ByteArray) (e : ElfFile) (n off len ph sh : Nat) (phs : Array ByteArray)
    (k : β → Except String δ) :
    runLayout q c w s e n off len ph sh phs (f a) k =
    runLayout p b v s e n off len ph sh phs a (fun x => k (f x)) := by
  simp only [layout_eq,layout,put,pure_bind,program_transfer f p q put]
  split
  all_goals
    generalize programRows p ph phs _ = z
    cases z with
    | error _ => rfl
    | ok z =>
      simp only [Except.map,bind,Except.bind]
      rw [section_transfer f p q put]
      generalize sectionRows p e s n sh z = u
      cases u with
      | error _ => rfl
      | ok u =>
        rcases u with ⟨r,ok⟩
        simp only [Except.map]
        rw [symbol_transfer f p q put b c byte v w val]
        generalize symbolRows p b v e n r = z
        cases z <;> rfl

end Patchelf.Elf.ResolutionCache.Phases
