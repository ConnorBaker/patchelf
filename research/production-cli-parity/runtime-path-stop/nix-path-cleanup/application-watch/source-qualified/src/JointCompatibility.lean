import JointChoice
import Lean.Elab.Tactic.Basic
import Lean.Util.FoldConsts
namespace Patchelf.Research.JointWatch
open Elf Elf.ClassView Elf.StoredNeeded MappedPathSet Apps Lean
/-- Discover the actual imported compilation-unit name even when Lean was invoked from a subdirectory. -/
private def helper [Monad m] [MonadEnv m] [MonadError m] (short : Name) : m Ident := do
  let body := (← getConstInfo `Patchelf.Research.JointWatch.preferred).value!
  let some name := body.getUsedConstants.find? (fun n => privateToUserName? n == some `Patchelf.Research.JointWatch.finish)
    | throwError "the preferred chooser no longer uses its shared finish helper"
  return mkCIdent ((privatePrefix? name).get! ++ `Patchelf.Research.JointWatch ++ short)
elab "choicePrivate%" n:ident : term => do Elab.Term.elabTerm (← helper n.getId) none
elab "unfoldChoice" n:ident : tactic => do Elab.Tactic.evalTactic (← `(tactic| unfold $(← helper n.getId):ident))
private theorem map_alt (f : α → β) (a b : Except String α) :
    (f <$> (a <|> b)) = ((f <$> a) <|> (f <$> b)) := by cases a <;> rfl
private theorem map_bind (f : α → β) (a : Except String γ) (k : γ → Except String α) :
    (f <$> (a >>= k)) = (a >>= fun x => f <$> k x) := by cases a <;> rfl
private theorem alt_assoc (a b c : Except String α) :
    ((a <|> b) <|> c) = (a <|> (b <|> c)) := by cases a <;> rfl
private theorem erase_mark (a : Except String α) (p : α → Prop) (hp : ∀ x, a = .ok x → p x) :
    (Subtype.val <$> (do let ⟨x,h⟩ ← marked a; pure (⟨x,hp x h⟩ : Subtype p))) = a := by cases a <;> rfl
private theorem map_accept (src qs before s text force candidate) :
    Subtype.val <$> (choicePrivate% acceptChecked) src qs before s text force candidate =
      Apps.accept src qs before s text force candidate := by
  apply erase_mark

private abbrev tail (src qs before s text force) :=
  (MappedPathSet.stored src s (if force then 15 else 29) text >>= (choicePrivate% finish) src qs before s text force)
    <|> (shortened src s text force >>= (choicePrivate% finish) src qs before s text force)

private theorem old_eq (src qs before s text force ordinary) :
    Apps.choose src qs before s text force ordinary =
      Subtype.val <$> (preferred src qs before s text force ordinary <|> tail src qs before s text force) := by
  unfold Apps.choose preferred tail
  unfoldChoice finish
  simp only [map_alt,map_bind,map_accept,alt_assoc]

theorem choose_unqualified (hq : qualify src s hs qs text force = .error e) (hr : readWatch src qs = .ok before) :
    Subtype.val <$> choose src qs before s text force ordinary hs hr = Apps.choose src qs before s text force ordinary := by
  rw [old_eq]
  cases hp : preferred src qs before s text force ordinary <;> simp only [choose,hp,hq] <;> rfl
theorem set_unqualified (hn : text.data.contains 0 = false) (hs : pathNameSource src = .ok (some s))
    (hr : readWatch src qs = .ok before) (hq : qualify src s hs qs text force = .error e) :
    set src qs text force ordinary = Apps.set src qs text force ordinary := by
  rw [(choicePrivate% set_eq) hn hs hr]
  have hc := choose_unqualified (ordinary := ordinary) hq hr
  have nn : (0 : UInt8) ∉ text.data := by simpa using hn
  cases h : choose src qs before s text force ordinary hs hr <;>
    simp [Apps.set,need,nn,hs,hr,← hc,h,Functor.map,Except.map,bind,Except.bind,pure,Except.pure]

private theorem guard_false {b : Bool} (ok : need (!b) msg = .ok u) : b = false := by
  cases b with | false => rfl | true => exact nomatch ok

theorem previous_success (h : Apps.set src qs text force ordinary = .ok old) :
    ∃ out, set src qs text force ordinary = .ok out := by
  unfold Apps.set at h
  obtain ⟨_,valid,step⟩ := (choicePrivate% from_bind) h
  have hn := guard_false valid
  obtain ⟨os,hs,step⟩ := (choicePrivate% from_bind) step
  cases os with
  | none => exact nomatch step
  | some s =>
    obtain ⟨before,hr,_⟩ := (choicePrivate% from_bind) step
    cases hq : qualify src s hs qs text force with
    | error _ => exact ⟨old,(set_unqualified hn hs hr hq).trans h⟩
    | ok q => obtain ⟨r,ok⟩ := set_useful hn hs hr hq ordinary; exact ⟨_,ok⟩
end Patchelf.Research.JointWatch
