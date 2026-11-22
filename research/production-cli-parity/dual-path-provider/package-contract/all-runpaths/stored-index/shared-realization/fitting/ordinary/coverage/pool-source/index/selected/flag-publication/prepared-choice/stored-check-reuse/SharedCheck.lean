module
public import Patchelf.Elf.MappedPathSet
@[expose] public section
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView MappedPathSet
namespace StoredCompact

private theorem unitBind {x : Except ε Unit} {k : Unit → Except ε α} :
    (x >>= k) = .ok y ↔ x = .ok () ∧ k () = .ok y := by
  cases x <;> simp [bind, Except.bind]

private theorem checkedReturn (h : check src s text force out = .ok result) :
    check src s text force result = .ok result := by
  obtain ⟨_,rest⟩ := unitBind.mp h
  suffices result = out by simpa only [this] using h
  rcases fresh : pathNameSource out with e | _ | t <;> simp [fresh,bind,Except.bind,throw] at rest
  unfold checkElected at rest
  simp only [unitBind] at rest
  exact (Except.ok.inj rest.2.2.2.2.2).symm

private theorem acceptedFinish (h : finish src s text force candidate none = .ok result) :
    check src s text force result = .ok result := by
  cases hc : check src s text force ((cleanup src s candidate).toOption.getD candidate) with
  | ok x =>
    have eqn : x = result := Except.ok.inj (by simpa only [finish,hc,pure,Except.pure] using h)
    exact eqn ▸ checkedReturn hc
  | error e => simp [finish,hc,throw] at h

private theorem acceptsBind {p : Except String ByteArray}
    (h : (p >>= fun x => finish src s text force x none) = .ok result) :
    check src s text force result = .ok result := by
  cases p with
  | error e => contradiction
  | ok x => exact acceptedFinish h


theorem chooseSet_checked (h : chooseSet src (some s) text force op = .ok result) :
    check src s text force result = .ok result := by
  cases hi : check src s text force src with
  | ok x =>
    obtain rfl : x = result := Except.ok.inj (by simpa only [chooseSet,hi,pure,Except.pure] using h)
    exact checkedReturn hi
  | error _ =>
    cases ho : op >>= fun out => finish src s text force out none with
    | ok x =>
      obtain rfl : x = result := Except.ok.inj (by simpa only [chooseSet,hi,ho,pure,Except.pure] using h)
      exact acceptsBind ho
    | error _ =>
      cases hs : stored src s (if force then 15 else 29) text >>= fun out => finish src s text force out none with
      | ok x =>
        obtain rfl : x = result := Except.ok.inj (by simpa only [chooseSet,hi,ho,hs,pure,Except.pure] using h)
        exact acceptsBind hs
      | error _ =>
        apply acceptsBind (p := shortened src s text force)
        simpa only [chooseSet,hi,ho,hs,pure,Except.pure] using h

theorem electedIdentity (seen : pathNameSource src = .ok (some s)) :
    check src s text force src = checkElected src s s text force src := by
  cases r : hasRequestRole s text <;> simp [check,checkElected,need,r,seen,bind,Except.bind,pure,Except.pure]
end StoredCompact
