import ModePublication
open Patchelf.Elf OriginalComparison.ForceCLI
def main (args : List String) : IO Unit := do
  let dest :: files := args | throw (IO.userError "DEST INPUTS")
  let mut i := 0
  for file in files do
    let src ← IO.FS.readBinFile file
    let leaf := s!"{i}-{(System.FilePath.mk file).fileName.getD "image"}"
    let output := (System.FilePath.mk dest) / leaf
    match originalCommand src "$ORIGIN/providers" output.toString file with
    | .error why => IO.println (repr (i,file,"declined",why))
    | .ok ⟨plan,_⟩ =>
      IO.FS.writeBinFile output (StoredNeeded.emit src plan.plan.words)
      IO.println (repr (i,file,"qualified",plan.plan.words.length))
    i := i+1
