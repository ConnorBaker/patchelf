import ModePublication
open Patchelf.Elf OriginalComparison.ForceCLI

def main (args : List String) : IO Unit := do
  let mode :: dest :: files := args | throw (IO.userError "MODE DEST INPUTS")
  let force := mode == "forced"
  for file in files do
    let src ← IO.FS.readBinFile file
    let output := (System.FilePath.mk dest) / ((System.FilePath.mk file).fileName.getD "image")
    match originalCommand src "$ORIGIN/providers" output.toString file force with
    | .error why => IO.println (repr (file,"declined",why))
    | .ok ⟨plan,_⟩ =>
      IO.FS.writeBinFile output (StoredNeeded.emit src plan.plan.words)
      IO.println (repr (file,"qualified",plan.plan.words.length))
