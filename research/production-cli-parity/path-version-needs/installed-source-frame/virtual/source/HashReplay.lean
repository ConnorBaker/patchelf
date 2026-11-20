import MappedNameCells

namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded Patchelf.Research.Soname
abbrev ReadHash := Nat → Nat → Except String ByteArray
def Refines (old new : Except String α) := ∀ a, old = .ok a → new = .ok a
theorem refine_refl (x : Except String α) : Refines x x := fun _ => id
theorem refine_bind {x y : Except String α} {f g : α → Except String β}
    (h : Refines x y) (k : ∀ a, Refines (f a) (g a)) : Refines (x >>= f) (y >>= g) := by
  intro b got
  cases p : x with
  | error e => simp [p,bind,Except.bind] at got
  | ok a => exact (show (y >>= g) = .ok b by
      rw [h a p]; apply k; simpa [p,bind,Except.bind] using got)
theorem refine_loop {xs : List α} {s : β} {f g : α → β → Except String (ForInStep β)}
    (h : ∀ i z, Refines (f i z) (g i z)) : Refines (forIn xs s f) (forIn xs s g) := by
  induction xs generalizing s with
  | nil => exact refine_refl _
  | cons a xs ih =>
    simp only [List.forIn_cons]
    apply refine_bind (h _ _)
    intro step
    cases step with
    | done => exact refine_refl _
    | yield => apply ih
theorem refine_range {r : Std.Legacy.Range} {s : β} {f g : Nat → β → Except String (ForInStep β)}
    (h : ∀ i z, Refines (f i z) (g i z)) : Refines (forIn r s f) (forIn r s g) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact refine_loop h

theorem refine_ite (c : Prop) [Decidable c] {a b d e : Except String α} (l : Refines a b) (r : Refines d e) :
    Refines (if c then a else d) (if c then b else e) := by split <;> assumption

macro "hash_mono" h:ident : tactic => `(tactic|
  repeat' first
    | exact refine_refl _
    | assumption
    | apply $h
    | refine refine_bind ?_ (fun val => ?_)
    | refine refine_range (fun i s => ?_)
    | apply refine_ite
    | (dsimp only; split <;> simp_all only))
theorem gnu_refines (f : Format) (a b : ReadHash) (h : ∀ x n, Refines (a x n) (b x n)) (addr limit word : Nat) :
    Refines (MappedVersym.gnuLookup f a addr limit word) (MappedVersym.gnuLookup f b addr limit word) := by
  unfold MappedVersym.gnuLookup
  hash_mono h
theorem sysv_refines (f : Format) (a b : ReadHash) (h : ∀ x n, Refines (a x n) (b x n)) (addr buckets limit : Nat) :
    Refines (MappedVersym.sysvLookup f a addr buckets limit) (MappedVersym.sysvLookup f b addr buckets limit) := by
  unfold MappedVersym.sysvLookup
  hash_mono h
  rename_i heads bucket outer iteration state _ _
  cases state.snd.snd.snd[state.snd.snd.fst]? <;> hash_mono h
end Patchelf.Elf.ClassView.RuntimePathStop
