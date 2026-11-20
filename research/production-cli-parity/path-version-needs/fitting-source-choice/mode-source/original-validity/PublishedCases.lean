import ModePublication
open Patchelf.Elf OriginalComparison.ForceCLI
def main (args : List String) : IO Unit := do
  let dest :: files := args | throw <| IO.userError "output directory and original input files required"
  for f in files do
    let src ← IO.FS.readBinFile f
    let path := (System.FilePath.mk dest) / ((System.FilePath.mk f).fileName.getD "image")
    match originalCommand src "$ORIGIN/providers" path.toString f with
    | .error reason => IO.println (repr (f,reason))
    | .ok ⟨proof,_⟩ =>
      let emitted := StoredNeeded.emit src proof.plan.words
      IO.FS.writeBinFile path emitted
      IO.println (repr (f,proof.plan.words.length,emitted.size))
