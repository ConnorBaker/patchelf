import PublicCommand
namespace Patchelf.Research.TinyInterpreter
open Elf CLI

def normalArgs (dest : String) : FlagArgs :=
  {values := [("--output",.inl dest),("--page-size",.inl "16"),("--set-interpreter",.inr newPath)],
   files := #["input.elf"]}

def normalOptions (dest : String) : Options := {outputPath := some ⟨dest⟩,pageSize := some 16}

private theorem left (v : α) (k : α → IO β) : (pure v >>= k : IO β) = k v := rfl
private theorem getRun (st : FlagFileState) : (get : FlagRun FlagFileState).run st = pure (st,st) := rfl
set_option linter.unusedSimpArgs false in
theorem stepState (b : ByteArray) (old next : ProgramEditSource)
    (h : old.step b (setInterp := some newPath) = .ok next) :
    (flagStep (.ok (.bytes b)) (setInterp := some newPath)).run ⟨old,none,none⟩ =
      pure ((), ⟨next,none,none⟩) := by
  unfold flagStep
  dsimp only
  rw [StateT.run_bind, StateT.run_pure,left]
  rw [StateT.run_bind,getRun,left]
  simp only [Option.isNone_some,Bool.and_false,Bool.false_eq_true,if_false]
  rw [StateT.run_bind, StateT.run_pure,left]
  dsimp only
  rw [show (OldSections.Edit.other == OldSections.Edit.path) = false from rfl,h]
  rfl
end Patchelf.Research.TinyInterpreter
