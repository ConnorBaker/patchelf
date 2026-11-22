import RunProgress
import SelectedPackage
open Patchelf Elf ClassView CLI OriginalSelection StoredNeeded
namespace PackageSet

theorem context (roster : cfg.consumers = [observe raw]) :
    checkFileContext cfg src out = .ok () ↔ Denotes src out raw := by
  rw [checkFileContext,roster]
  change (((observe raw).check src out >>= fun _ => Except.ok ()) = _) ↔ _
  rw [← observed]
  cases h : (observe raw).check src out with
  | error _ => rfl
  | ok u => cases u; rfl

def file (cfg : Options) (src raw : ByteArray) (dest path : String) (keep : Bool)
    (mode : cfg.forceRpath = false) (roster : cfg.consumers = [observe raw])
    (cls : src[4]? = some 2) (little : src[5]? = some 1) :
    Except String (PLift (∀ w start, IO.FS.readBinFile ⟨path⟩ w = .ok src start →
      let a := OrdinaryRun.args raw dest path keep
      let run := flagFile a cfg ⟨path⟩ (some storedOnly) w
      (∃ (b : ByteArray × Option ByteArray), ∃ u, ∃ checked : checkFileContext cfg src b.1 = .ok (), Denotes src b.1 raw ∧
        run = commitChecked a cfg ⟨path⟩ src b checked u) ∨
      (∃ e u, (match e with | IO.Error.userError _ => False | _ => True) ∧ run = .error e u) ∨
      (∃ e u v, Log.debug "using class-indexed DYNAMIC path realization" u = .error e v ∧ run = .error e v))) := do
  let s ← selected src raw dest path cfg keep mode roster
  return ⟨by
    intro w start read
    dsimp only
    have cmd : command raw dest path keep = OrdinaryRun.args raw dest path keep := by cases keep <;> rfl
    have witness := s.offer
    rw [cmd] at witness
    rcases OrdinaryRun.file cfg raw src dest path keep w start read cls little witness with
      ⟨b,v,_,h⟩ | ⟨e,v,_,h⟩ | remaining
    · split at h
      · rename_i checked
        exact .inl ⟨b,v,checked,(context roster).mp checked,h⟩
      · exact .inl ⟨_,v,s.checked,(context roster).mp s.checked,h⟩
    · cases e <;> first
        | exact .inl ⟨_,v,s.checked,(context roster).mp s.checked,h⟩
        | exact .inr (.inl ⟨_,v,True.intro,h⟩)
    · exact .inr (.inr remaining)⟩
end PackageSet
#print axioms PackageSet.file
