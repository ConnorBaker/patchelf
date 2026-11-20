import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet
namespace ChangedRole
theorem writtenNone (b : ByteArray) (r : List Span) :
    ((DynamicRows.write b [] r).toOption.getD b) = b := by
  unfold DynamicRows.write
  split <;> rfl

private theorem keepsBind (first : Except String α) (next : α → Except String ByteArray) (b : ByteArray)
    (h : ∀ x, ((next x).toOption.getD b) = b) : ((first >>= next).toOption.getD b) = b := by
  cases first with
  | error e => rfl
  | ok value => exact h value

theorem cleanupNoPaths (src : ByteArray) (s : PathNameSource) (b : ByteArray)
    (role : PathNameRole) (area : Span)
    (old : pools src s = .ok [(role,area)]) (h p y n : Nat)
    (rs : role.rows = #[(0x6ffffef5,h),(5,p),(6,y),(10,n),(11,24)]) :
    (cleanup src s b).toOption.getD b = b := by
  unfold cleanup
  apply keepsBind; intro target
  cases target with
  | none => rfl
  | some target =>
    cases allowed : (!(supported s && supported target && bounded s && bounded target)) with
    | true => simp only [allowed,if_true]; rfl
    | false =>
      simp only [allowed,Bool.false_eq_true,if_false,pure_bind]
      apply keepsBind; intro plan
      apply keepsBind; intro targets
      apply keepsBind; intro spelled
      apply keepsBind; intro linked
      apply keepsBind; intro reads
      rw [old]
      change ((pools b target >>= _).toOption.getD b) = b
      apply keepsBind; intro newPools
      have five {β : Type} (init : β) (g : (Nat × Nat) → β → Except String (ForInStep β)) :
          forIn (#[(0x6ffffef5,h),(5,p),(6,y),(10,n),(11,24)] : Array (Nat × Nat)) init g =
            forIn [(0x6ffffef5,h),(5,p),(6,y),(10,n),(11,24)] init g := by
        rw [←Array.forIn_toList]
      cases newPools with
      | nil =>
        simp [List.forIn_cons,List.forIn_nil,rs,five,pathTag,Bind.bind,Except.bind,Pure.pure,Except.pure]
        exact writtenNone b reads
      | cons first rest =>
        rcases first with ⟨newRole,newArea⟩
        cases rest <;>
          simp [List.forIn_cons,List.forIn_nil,rs,five,pathTag,Bind.bind,Except.bind,Pure.pure,Except.pure]
        all_goals exact writtenNone b reads
end ChangedRole
