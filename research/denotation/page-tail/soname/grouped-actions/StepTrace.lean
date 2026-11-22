import Patchelf.CLI.Flags

namespace StepTrace
open Patchelf Patchelf.CLI Patchelf.Elf

private theorem leftIO (x : α) (f : α → IO β) : (pure x >>= f : IO β) = f x := rfl
private theorem getRun (s : FlagFileState) : (get : FlagRun FlagFileState).run s = pure (s,s) := rfl

/-- Reached bytes, actual step diagnostics, and subsequent IO on ordinary files. -/
theorem bytes_then (src : ProgramEditSource) (notes : Option ClassView.NoteFrame)
    (out : ByteArray) (edit : OldSections.Edit) (k : FlagRun α) :
    ((flagStep (.ok (.bytes out)) edit) *> k).run ⟨src, none, notes⟩ = (if out == src.bytes then k.run ⟨src, none, notes⟩ else do
      let next ← IO.ofExcept ((src.step out (edit == .path)).mapError CliError.message)
      k.run ⟨next, none, notes⟩) := by
  change (((flagStep (.ok (.bytes out)) edit).run ⟨src, none, notes⟩) >>= fun r => k.run r.2) = _
  unfold flagStep
  cases h : out == src.bytes <;>
    simp only [StateT.run_bind, StateT.run_pure, leftIO, getRun, h, Bool.false_and,
      Bool.false_eq_true, Bool.true_and, Option.isNone_none, if_true, if_false]
  cases hs : src.step out (edit == .path) <;> rfl

theorem refused_then (src : FlagFileState) (e : CliError) (edit : OldSections.Edit) (k : FlagRun α) :
    ((flagStep (.error e) edit) *> k).run src = throw (IO.userError e.message) := rfl

end StepTrace
