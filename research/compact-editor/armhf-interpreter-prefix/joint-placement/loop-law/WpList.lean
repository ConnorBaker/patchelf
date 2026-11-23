import Std.Do.Triple.SpecLemmas
open Std.Do

private theorem stableWP [Monad m] [WPMonad m ps] {α β : Type u} (xs : List α) (b : β)
    (f : α → β → m (ForInStep β)) (h : ∀ x ∈ xs, f x b = pure (.yield b)) :
    Triple (forIn xs b f) (⌜b = b⌝) (⇓ v => ⌜v = b⌝) := by
  let inv : PostCond β ps := (⇓ v => ⌜v = b⌝)
  change Triple _ (inv.1 b) inv
  rw [← List.attach_map_subtype_val xs, List.forIn_map]
  apply Spec.forIn_list_const_inv
  intro x s
  apply SPred.pure_elim'
  rintro rfl
  rw [h x.val x.property]
  exact Triple.pure _ (SPred.pure_intro rfl)

theorem wpExcept {α β ε : Type u} (xs : List α) (b : β) (f : α → β → Except ε (ForInStep β))
    (h : ∀ x ∈ xs, f x b = .ok (.yield b)) : forIn xs b f = .ok b := by
  have loop := stableWP xs b f h
  cases eqn : forIn xs b f with
  | error e => rw [eqn] at loop; exact False.elim (loop rfl)
  | ok z => rw [eqn] at loop; exact congrArg Except.ok (loop rfl)

theorem wpId {α β : Type u} (xs : List α) (b : β) (f : α → β → Id (ForInStep β))
    (h : ∀ x ∈ xs, f x b = .yield b) : forIn xs b f = b :=
  stableWP (m := Id) xs b f h rfl
