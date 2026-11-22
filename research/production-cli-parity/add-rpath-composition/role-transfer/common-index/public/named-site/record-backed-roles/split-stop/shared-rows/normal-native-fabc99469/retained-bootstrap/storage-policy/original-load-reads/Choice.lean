import OriginalPlan
open Patchelf Elf ClassView EarlierRoot StoredNeeded PoolAppend
namespace BootstrapPrefix

private theorem bind_congr_right {x : Except String α} (f g : α → Except String β)
    (h : ∀ a,f a=g a) : x >>= f = x >>= g := by rw [funext h]

theorem traverse_selected (src text) (k : Placement → Except String β) :
    selected src text >>= k = traversePlan src text k := by
  unfold selected traversePlan
  simp only [bind_assoc]
  repeat' (apply bind_congr_right; intro)
  split <;> rfl

private theorem bind_ok {x : Except String α} {k : α → Except String β}
    (h : x >>= k = .ok b) : ∃ a,x=.ok a ∧ k a=.ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

theorem guarded_writes (p : Placement) (success : guarded src p=.ok b) : p.realize src=.ok b := by
  cases p
  unfold guarded at success
  unfold Placement.realize Placement.metadata Placement.ph
  dsimp only at success ⊢
  repeat' obtain ⟨_,fact,success⟩ := bind_ok success
  simp_all only [pure,Except.pure,bind,Except.bind,Except.ok.injEq]

theorem emitted (p : Placement) (selection : selected src text=.ok p) (success : insert src text=.ok out)
    (fit : FitsAll (p.fields src) src.size) (owners : SymbolOwners.selections p.v src #[p.dyn,p.pool]=.ok os)
    (sized : p.Sized src) : out=emit src (p.words src os) := by
  rw [insert_traverse,←traverse_selected,selection] at success
  exact Except.ok.inj ((guarded_writes p success).symm.trans (realize_eq p src fit owners sized))
end BootstrapPrefix
