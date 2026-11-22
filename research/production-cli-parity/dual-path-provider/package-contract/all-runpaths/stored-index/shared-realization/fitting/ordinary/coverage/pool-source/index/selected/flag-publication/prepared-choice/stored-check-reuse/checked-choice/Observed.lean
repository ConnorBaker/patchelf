module
public import Certified
@[expose] public section
open Patchelf Patchelf.Elf ClassView MappedPathSet Certified
namespace Certified

theorem elected_eq (src s t text force out empty) :
    elected src s t text force out empty = checkElected src s t text force out empty := by
  simp only [elected,accepted,checkElected, bind_assoc]

private theorem unitBind {x : Except ε Unit} {k : Unit → Except ε α} :
    (x >>= k) = .ok y ↔ x = .ok () ∧ k () = .ok y := by
  cases x <;> simp [bind, Except.bind]
theorem rights (h : accepted src s t text force out empty = .ok ()) :
    hasRequestRole s text = true ∧ (policies t == policies s) = true := by
  simp only [accepted,unitBind] at h
  obtain ⟨a,_,p,_,_⟩ := h
  constructor
  · unfold need at a; split at a <;> simp_all
  · unfold need at p; split at p <;> simp_all

theorem read_checked (x : Checked src s text force empty) : checked src s text force x.val empty = .ok x.val := by
  obtain ⟨out,t,seen,ok⟩ := x
  simp only [checked,inspect,need,(rights ok).1,ite_true,bind,Except.bind,pure,Except.pure]
  split <;> rename_i h
  · simp_all
  · simp_all
  · split <;> simp_all [Except.map]

theorem checked_eq (src s text force out empty) :
    checked src s text force out empty = check src s text force out empty := by
  simp only [checked,inspect,check,← elected_eq,elected]
  cases req : need (hasRequestRole s text) "no acquired DYNAMIC for requested path" with
  | error _ => rfl
  | ok _ =>
    simp only [bind,Except.bind]
    split <;> rename_i seen
    · simp [seen,Except.map]
    · simp [seen,Except.map,throw]; rfl
    · split <;> rename_i h <;> simp [seen,h,Except.map,pure,Except.pure]

end Certified
