import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView
namespace OrdinaryNames
abbrev Holds (x : Except String α) (P : α → Prop) := ∀ y, x = .ok y → P y
theorem bindRight (x : Except String α) (k : α → Except String β)
    (h : ∀ a, Holds (k a) P) : Holds (x >>= k) P := by
  cases x with | error e => intro y eq; contradiction | ok a => exact h a
theorem bindGot (x : Except String α) (k : α → Except String β)
    (h : ∀ a, x = .ok a → Holds (k a) P) : Holds (x >>= k) P := by
  cases x with | error e => intro y eq; contradiction | ok a => exact h a rfl
theorem ifH (c : Prop) [Decidable c] (x y : Except String α) (P : α → Prop)
    (hx : Holds x P) (hy : Holds y P) : Holds (if c then x else y) P := by split <;> assumption
theorem pureH (h : P a) : Holds (pure a) P := by intro _ eq; cases eq; exact h
theorem invLoop (xs : List α) (f : α → β → Except String (ForInStep β))
    (P : β → Prop) (step : ∀ x s, P s → Holds (f x s) (fun y => P (match y with | .done r | .yield r => r)))
    (start : P init) : Holds (forIn xs init f) P := by
  induction xs generalizing init with
  | nil => exact pureH start
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bindGot; intro y eq
    have kept := step x init start _ eq
    cases y with | done r => exact pureH kept | yield r => exact ih kept

def Decoded (r : PathNameRole) := pathRoleStrings r.pool r.rows = .ok r.strings
def Traced (s : PathNameSource) := (∀ r ∈ s.linked, Decoded r) ∧ ∀ w ∈ s.worlds, ∀ r ∈ w.2, Decoded r

set_option maxHeartbeats 500000 in
theorem traced (src : ByteArray) : Holds (pathNameSource src) (fun a => ∀ s, a=some s → Traced s) := by
  unfold pathNameSource pathNameSourceFor
  cases hf : identify (src.extract 0 16) with
  | error e => exact pureH (by simp)
  | ok f =>
    simp only [pure_bind]
    split
    · exact pureH (by simp)
    · apply bindRight; intro v
      apply bindGot; intro pair hpair
      have link : ∀ r ∈ pair.fst, Decoded r := by
        rw [← Array.forIn_toList] at hpair
        apply invLoop _ _ (fun p => ∀ r ∈ p.fst, Decoded r) _ (by simp) _ hpair
        intro sec cur old
        split
        · split
          · apply bindRight; intro _
            split
            · apply bindRight; intro _; exact pureH old
            · apply bindRight; intro rows
              apply bindGot; intro refs eq; apply pureH
              intro r hr
              rcases Array.mem_push.mp hr with earlier | rfl
              · exact old _ earlier
              · exact eq
          · exact fun _ h => nomatch h
        · exact pureH old
      split
      · apply bindRight; intro worlds
        apply bindGot; intro final hfinal
        apply pureH; intro s hs; cases hs; refine ⟨link,?_⟩
        apply invLoop _ _ (fun ws => ∀ w ∈ ws, ∀ r ∈ w.2, Decoded r) _ (by simp) _ hfinal
        rintro ⟨pg,os⟩ zs old
        apply bindGot; intro rs h
        apply pureH; intro w hw
        rcases List.mem_append.mp hw with earlier | last
        · exact old _ earlier
        · obtain rfl := List.mem_singleton.mp last
          apply invLoop _ _ (fun xs => ∀ r ∈ xs, Decoded r) _ (by simp) _ h
          rintro ⟨ls,o⟩ a prior
          apply bindRight; rintro ⟨va,rows⟩; dsimp only
          split
          · apply bindRight; rintro ⟨_,pool⟩; try dsimp only
            have finish (decl : DeclaredSymbolNames) (uses : Array (Nat × Nat × Nat)) (extent : Span) :
                ∀ refs, pathRoleStrings pool rows = .ok refs →
                ∀ r ∈ a ++ [⟨⟨va,extent.len⟩,o,ls,rows,pool,decl,refs,uses⟩], Decoded r := by
              intro refs got r hr
              rcases List.mem_append.mp hr with earlier | last
              · exact prior _ earlier
              · obtain rfl := List.mem_singleton.mp last
                exact got
            apply ifH
            · apply bindRight; intro addr
              apply bindRight; intro counts
              apply ifH
              · apply bindRight; intro stride; apply bindRight; intro ok
                apply bindRight; intro first; apply bindRight; intro second
                apply bindGot; intro refs got; exact pureH (finish _ _ _ refs got)
              · apply bindRight; intro first; apply bindRight; intro second
                apply bindGot; intro refs got; exact pureH (finish _ _ _ refs got)
            · apply bindGot; intro refs got; exact pureH (finish _ _ _ refs got)
          · exact fun _ h => nomatch h
      · exact pureH (by intro s h; cases h; exact ⟨link,by simp⟩)
end OrdinaryNames
#print axioms OrdinaryNames.traced
