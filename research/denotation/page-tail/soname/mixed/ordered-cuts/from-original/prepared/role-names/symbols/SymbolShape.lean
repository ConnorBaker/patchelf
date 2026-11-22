import Refinement
import SymbolIndices
open Patchelf Elf ClassView FixedOrigin.GrowingNames
namespace OrdinaryNames
abbrev Group (P : Vector → Prop) (xs : DeclaredSymbolNames) := ∀ x ∈ xs, P x
def Groups (P : Vector → Prop) (s : PathNameSource) := Group P s.symbols ∧
  ∀ w ∈ s.worlds, ∀ r ∈ w.2, Group P r.symbols
private theorem push (p : Group P xs) (z : P x) : Group P (xs.push x) := by
  intro y h;rcases Array.mem_push.mp h with old | rfl
  · exact p _ old
  · exact z
private theorem arr (xs : List α) (f : α → DeclaredSymbolNames → E (ForInStep DeclaredSymbolNames))
    (h : ∀ x st, Group P st → Holds (f x st) (fun y => Group P (match y with | .done a | .yield a => a)))
    (initial : Group P a) : Holds (forIn xs a f) (Group P) := by
  apply invLoop xs f _ _ initial; intro x s old y eq; have a := h x s old y eq; cases y <;> exact a
set_option maxHeartbeats 800000 in
theorem shape_core (decode : Format → ByteArray → ByteArray → E Vector) (P : Vector → Prop)
    (good : ∀ f t p, Holds (decode f t p) P) (v f size read) :
    Holds (coreWith decode v f size read) (fun x => ∀ s, x=some s → Groups P s) := by
  unfold coreWith
  simp only [←Array.forIn_toList,pure_bind]
  apply bindGot; intro pair hp
  have linked : Group P pair.snd := by
    apply invLoop _ _ (fun a => Group P a.snd) _ (by simp [Group]) _ hp
    intro sec acc old; split
    · split
      · apply bindRight; intro _; apply bindRight; intro pool
        split
        · apply bindRight; intro table; apply bindGot; intro ys hy
          exact pureH (push old (good _ _ _ ys hy))
        · apply bindRight; intro rows;apply bindRight; intro _; exact pureH old
      · exact fun _ h => nomatch h
    · exact pureH old
  split
  · apply bindRight; intro ws; apply bindGot; intro worlds hw; apply pureH
    intro s hs;cases hs;refine ⟨linked,?_⟩
    apply invLoop _ _ (fun a => ∀ w ∈ a, ∀ r ∈ w.2, Group P r.symbols) _ (by simp) _ hw
    rintro ⟨pg,os⟩ acc prev; apply bindGot; intro roles hr; apply pureH; intro w hw
    rcases List.mem_append.mp hw with earlier | last
    · exact prev _ earlier
    · obtain rfl := List.mem_singleton.mp last
      apply invLoop _ _ (fun rs => ∀ r ∈ rs, Group P r.symbols) _ (by simp) _ hr
      rintro ⟨ls,o⟩ a prior
      apply bindRight; rintro ⟨va,rows⟩; dsimp only
      apply bindRight; intro ext; cases ext with
      | none => exact fun _ h => nomatch h
      | some extent =>
        apply bindRight; rintro ⟨_,pool⟩; dsimp only
        have finish (decl : DeclaredSymbolNames) (uses : Array (Nat × Nat × Nat)) (keep : Group P decl) :
            ∀ refs, ∀ r ∈ a ++ [⟨⟨va,extent.len⟩,o,ls,rows,pool,decl,refs,uses⟩], Group P r.symbols := by
          intro refs r h; rcases List.mem_append.mp h with old | last
          · exact prior _ old
          · obtain rfl := List.mem_singleton.mp last; exact keep
        apply ifH
        · apply bindRight; intro addr; apply bindRight; intro counts
          apply ifH
          first | (apply bindRight; intro stride;apply bindRight; intro ok) | skip
          all_goals
            apply bindGot; intro syms hs
            have first : Group P syms := by
              apply arr (P:=P) _ _ _ (by simp [Group]) syms hs
              intro sec st prev;apply bindRight;intro table;apply bindGot;intro ys hy
              exact pureH (push prev (good _ _ _ ys hy))
            apply bindGot; intro ds hd
            have second : Group P ds := by
              apply arr (P:=P) _ _ _ first ds hd
              intro count st prev;cases count with
              | none => exact pureH prev
              | some n =>
                apply bindRight; intro table;apply bindGot;intro ys hy
                exact pureH (push prev (good _ _ _ ys hy))
            apply bindRight; intro refs; exact pureH (finish _ _ second refs)
        · apply bindRight; intro refs; exact pureH (finish #[] _ (by simp [Group]) refs)
  · exact pureH (by intro s hs; cases hs; exact ⟨linked,by simp⟩)
end OrdinaryNames
