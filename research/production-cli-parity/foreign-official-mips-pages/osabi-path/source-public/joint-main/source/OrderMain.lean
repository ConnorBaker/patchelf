import GroupOrder
import LiteralRun
import LiteralDashMode
import Patchelf.Main
open Patchelf Elf ClassView StoredNeeded CLI ModeCommand.Literal
namespace GroupDispatch

theorem mainAction (n : Names text dest file) (plain : name.startsWith "@" = false)
    (clean : name.contains '�' = false) (pathFirst force : Bool) (src : ByteArray)
    (action : IO Unit) (phase : ∀ (debug : Bool) (w w' : Void IO.RealWorld),
      IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
      flagFile (ordered pathFirst text.toUTF8 name dest force #[file])
        (opts dest force debug) ⟨file⟩ w = action w') :
    let a := ordered pathFirst text.toUTF8 name dest force #[file]
    ∃ next : Bool → ByteArray → IO Unit,
      (∀ dbg, flagFile a (opts dest force dbg) ⟨file⟩ = (IO.FS.readBinFile ⟨file⟩ >>= next dbg)) ∧
      _root_.main (command pathFirst text name dest file force) = runOne file (fun dbg bytes =>
        if bytes = src then action else next dbg bytes) := by
  let argv := command pathFirst text name dest file force
  have head : _root_.main argv = runFlags argv true := by
    cases pathFirst <;> cases force <;> simp only [argv,command,GroupDispatch.argv,secondArgv,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, main, ModeIngress.force_dash,
      ModeIngress.output_dash, Bool.not_true, Bool.false_and] <;> rfl
  change ∃ _, _ ∧ _root_.main argv = _
  rw [head]
  apply run_one_args (ordered pathFirst text.toUTF8 name dest force #[file]) argv true src
    dest file (fun _ => action) force
  · cases pathFirst <;> cases force <;> rfl
  · exact n.destName
  · cases pathFirst <;> cases force <;> rfl
  · cases pathFirst <;> cases force <;> rfl
  · cases pathFirst <;> cases force <;> rfl
  · cases pathFirst <;> cases force <;> rfl
  · cases pathFirst <;> cases force <;> rfl
  · cases pathFirst
    · exact parsed n plain clean force
    · exact parsedSecond n plain clean force
  · exact phase
end GroupDispatch
#print axioms GroupDispatch.mainAction
