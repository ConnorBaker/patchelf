module
public import Choice
import PublicationProjection
@[expose] public section
open Patchelf Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView
open MappedPathSet
namespace StoredReuse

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

private theorem acceptsChoice {x : Except ε α} {y : Unit → Except ε α} (h : x.orElseLazy y = .ok a) :
    x = .ok a ∨ y () = .ok a := by
  cases x <;> simp_all [Except.orElseLazy]

theorem changed_checked (h : chooseChanged src s text force op = .ok result) :
    check src s text force result = .ok result := by
  unfold chooseChanged at h
  rcases acceptsChoice h with first | rest
  · exact acceptsBind first
  rcases acceptsChoice rest with second | third
  · exact acceptsBind second
  · exact acceptsBind third

theorem changed_exit {op : Except String ByteArray}
    (plain : text.data.contains 0 = false) :
    (do let out ← (chooseChanged src s text force op).toOption
        guard ((validateBytes out).isOk)
        (PathOccurrences.check src s text force out).toOption) =
    (do let out ← (chooseChanged src s text force op).toOption
        guard ((validateBytes out).isOk)
        if PathOccurrences.multiple s then (PathOccurrences.check src s text force out).toOption else some out) := by
  cases chosen : chooseChanged src s text force op with
  | error e => rfl
  | ok result =>
    cases single : PathOccurrences.multiple s with
    | true => rfl
    | false =>
      simp only [Except.toOption, bind, Option.bind]
      rw [PackageRpath.Publication.occurrence_of_check plain single (changed_checked chosen)]
      rfl

theorem storedMode_eq (src text e force) : storedMode? src text e force = storedMode' src text e force := by
  cases plain : text.data.contains 0 with
  | true => simp only [storedMode?,storedMode',plain,Bool.not_true,Bool.and_false]; rfl
  | false =>
    simp only [storedMode?,storedMode',chooseSet_eq]
    cases acq : (pathNameSource src).toOption with
    | none => rfl
    | some role =>
      cases role with
      | none => rfl
      | some s =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases iden : check src s text force src with
        | ok fixed => rfl
        | error err =>
          simp only [chooseSet',iden,Except.orElseLazy]
          simp only [← Option.bind_eq_bind]
          rw [changed_exit plain]
          rfl

end StoredReuse
