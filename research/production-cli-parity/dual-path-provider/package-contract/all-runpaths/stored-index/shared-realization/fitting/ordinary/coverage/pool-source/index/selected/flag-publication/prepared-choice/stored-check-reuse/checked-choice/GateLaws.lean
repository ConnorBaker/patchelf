module
public import ChoiceLaws
public import Stored
public import Equivalent
@[expose] public section
open Patchelf Elf ClassView MappedPathSet CLI Certified
namespace Certified

private theorem remaining_eq (original : pathNameSource src=.ok (some s))
    (failed : accepted src s s raw force src = .error why) (op recover) :
    (remaining src s raw force op recover).map Subtype.val = chooseSet src (some s) raw force op recover := by
  have head : (inspect src s raw force src).map Subtype.val = .error why := by
    rw [show (inspect src s raw force src).map Subtype.val = check src s raw force src from checked_eq ..,
      StoredCompact.electedIdentity original,← elected_eq]
    simp only [elected,failed,bind,Except.bind]
  rw [← chooser_eq,chooser]
  cases h : inspect src s raw force src with
  | ok value => simp [h,Except.map] at head
  | error e => rfl

private theorem bindOK {x : Except String α} {f : α → Except String β} (h : (x >>= f) = .ok b) :
    ∃ a, x=.ok a ∧ f a=.ok b := by cases x with | error => contradiction | ok a => exact ⟨a,rfl,h⟩

private theorem sameOutput (h : PathOccurrences.check src s raw force body=.ok out) : out=body := by
  unfold PathOccurrences.check at h
  obtain ⟨_ | t,_,h⟩ := bindOK h
  · contradiction
  · dsimp only at h
    split at h <;> (repeat obtain ⟨_,_,h⟩ := bindOK h) <;> exact (Except.ok.inj h).symm

private theorem gate (src s raw force out) :
    (do guard (!PathOccurrences.multiple s || (PathOccurrences.check src s raw force out).isOk)
        pure out) =
    (if PathOccurrences.multiple s then (PathOccurrences.check src s raw force out).toOption else some out) := by
  cases ns : PathOccurrences.multiple s with
  | false => rfl
  | true =>
    cases chk : PathOccurrences.check src s raw force out with
    | error e => rfl
    | ok value => rw [sameOutput chk]; rfl

private theorem changedResult (original : pathNameSource src=.ok (some s))
    (failed : accepted src s s raw force src = .error why) (op) :
    (do let p ← (remaining src s raw force op).toOption
        guard ((validateBytes p.val).isOk)
        guard (!PathOccurrences.multiple s || (PathOccurrences.check src s raw force p.val).isOk)
        pure p.val) =
    (do let out ← (chooseSet src (some s) raw force op).toOption
        guard ((validateBytes out).isOk)
        if PathOccurrences.multiple s then (PathOccurrences.check src s raw force out).toOption else some out) := by
  rw [← remaining_eq original failed op none]
  cases r : remaining src s raw force op with
  | error e => rfl
  | ok p => simp only [Except.map,Except.toOption,Option.bind_eq_bind,Option.bind_some]; exact congrArg (fun k => (guard ((validateBytes p.val).isOk) : Option Unit).bind fun _ => k) (gate ..)

theorem actual_eq (src text e force) : storedMode? src text e force = storedMode src text e force := by
  rw [StoredCompact.storedMode_eq]
  simp only [StoredCompact.storedMode,storedMode]
  cases original : pathNameSource src with
  | error _ => rfl
  | ok role =>
    cases role with
    | none => rfl
    | some s =>
      have seen : (Except.ok (ε := String) (some s)).toOption = some (some s) := rfl
      simp only [Option.bind_eq_bind,seen,Option.bind_some,← elected_eq,elected]
      cases h : accepted src s s text force src with
      | ok _ => rfl
      | error why =>
        have no : (Except.error (α := Unit) why).isOk = false := rfl
        have stop : (do let _ ← (Except.error (α := Unit) why); pure src) = (Except.error why : Except String ByteArray) := rfl
        simp only [no,stop,Bool.false_eq_true,if_false,← Option.bind_eq_bind]
        rw [changedResult original h]
        rfl

end Certified
