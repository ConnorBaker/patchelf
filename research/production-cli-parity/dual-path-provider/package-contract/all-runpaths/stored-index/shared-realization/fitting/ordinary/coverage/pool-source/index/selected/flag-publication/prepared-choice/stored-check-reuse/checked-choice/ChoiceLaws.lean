module
public import Observed
@[expose] public section
open Patchelf Patchelf.Elf ClassView MappedPathSet Certified
namespace Certified

private theorem mapBind (x : Except ε α) (f : α → Except ε β) (g : β → γ) :
    (x >>= f).map g = (x >>= fun a => (f a).map g) := by cases x <;> rfl

private theorem mapElse (x : Except ε α) (y : Unit → Except ε α) (f : α → β) :
    (x.orElseLazy y).map f = (x.map f).orElseLazy (fun _ => (y ()).map f) := by
  cases x <;> rfl

theorem finish_eq (src s text force bytes repair) :
    finishBytes src s text force bytes repair = finish src s text force bytes repair := by
  change (finishKnown src s text force bytes repair).map Subtype.val = _
  unfold finishKnown finish
  generalize (cleanup src s bytes).toOption.getD bytes = base
  dsimp only
  have same (b) : (inspect src s text force b).map Subtype.val = check src s text force b :=
    checked_eq src s text force b false
  cases a : inspect src s text force base with
  | ok out =>
    have observed := same base
    simp only [a,Except.map] at observed
    simp only [← observed, pure, Except.pure, Except.map]
  | error first =>
    have observed := same base
    simp only [a,Except.map] at observed
    simp only [← observed]
    cases repair with
    | none => rfl
    | some callback =>
      have repaired : (callback base >>= inspect src s text force).map Subtype.val =
          (callback base >>= check src s text force) := by simp only [mapBind,same]
      cases alt : callback base >>= inspect src s text force with
      | ok candidate =>
        simp only [alt,Except.map] at repaired
        simp only [alt,← repaired,pure,Except.pure,Except.map]
      | error failure =>
        simp only [alt,Except.map] at repaired
        simp only [alt,← repaired]
        rfl

theorem chooser_eq (src source text force ordinary recover) :
    chooser src source text force ordinary recover = chooseSet src source text force ordinary recover := by
  cases source with
  | none => rfl
  | some s =>
    let visit := fun out => finish src s text force out recover
    have item (out) : (finishKnown src s text force out recover).map Subtype.val = visit out :=
      finish_eq src s text force out recover
    have initial : (inspect src s text force src).map Subtype.val = check src s text force src :=
      checked_eq src s text force src false
    simp only [chooser,remaining,mapElse,mapBind,item,initial,chooseSet]
    cases h : check src s text force src with
    | ok value => rfl
    | error msg =>
      cases a : ordinary >>= visit with
      | ok result => rfl
      | error bad =>
        cases b : stored src s (if force then 15 else 29) text >>= visit <;>
          rfl

end Certified
